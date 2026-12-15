import Subthree.SupportSequence

/-! View a generator as a rectangular Hilbert space vector. The
projection acts on the left on these vectors, and on both sides
on kernels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable (A : Generator I J n)

lemma vector_bound : ∀ᶠ i in U, ‖(√(n i:ℝ))⁻¹ • A.T i‖ ≤ A.C := by
  filter_upwards [A.second] with i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases (Real.sqrt_nonneg (n i:ℝ)).eq_or_lt with he|hp
  · rw [← he,_root_.inv_zero,zero_mul]
    exact A.nn
  rw [inv_mul_le_iff₀ hp,mul_comm]
  exact hi

def vector : Seq (Mats I J) := Ultra.Seq.mk _ (Controlled.of_bound A.vector_bound)

def elem := image A.vector

end Generator

structure Projector (I : ℕ → Type) [∀ i, Fintype (I i)] where
  P : ∀ i, Mats I I i
  proj : ∀ i, IsProj (P i)

namespace Projector

variable (E : Projector I)

def action : Multiplier I I := ⟨E.P,1,zero_le_one,Eventually.of_forall fun i => (E.proj i).bound⟩

def left (J : ℕ → Type) [∀ i, Fintype (J i)] := (E.action.left J).lift
def right (J : ℕ → Type) [∀ i, Fintype (J i)] := (E.action.right J).lift

lemma left_idem (x : Space (Mats I J)) : E.left J (E.left J x) = E.left J x := by
  obtain ⟨u,rfl⟩ := representative x
  rw [left,Maps.lift_image,Maps.lift_image]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change E.P i * (E.P i * u.val i) = E.P i * u.val i
  rw [← Matrix.mul_assoc,(E.proj i).square]

lemma right_idem (x : Space (Mats J I)) : E.right J (E.right J x) = E.right J x := by
  obtain ⟨u,rfl⟩ := representative x
  rw [right,Maps.lift_image,Maps.lift_image]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change u.val i * E.P i * E.P i = u.val i * E.P i
  rw [Matrix.mul_assoc,(E.proj i).square]

lemma left_self (x y : Space (Mats I J)) : ⟪E.left J x,y⟫ = ⟪x,E.left J y⟫ := by
  apply Maps.adjoints
  refine Eventually.of_forall fun i X Y => ?_
  change ⟪E.P i*X,Y⟫ = ⟪X,E.P i*Y⟫
  rw [move_left,(E.proj i).symm]

lemma right_self (x y : Space (Mats J I)) : ⟪E.right J x,y⟫ = ⟪x,E.right J y⟫ := by
  apply Maps.adjoints
  refine Eventually.of_forall fun i X Y => ?_
  change ⟪X*E.P i,Y⟫ = ⟪X,Y*E.P i⟫
  rw [move_right,(E.proj i).symm]

lemma right_norm (x : Space (Mats J I)) : ‖E.right J x‖ ≤ ‖x‖ :=
  ((E.action.right J).bound_limit x).trans_eq (one_mul _)

lemma left_norm (x : Space (Mats I J)) : ‖E.left J x‖ ≤ ‖x‖ :=
  ((E.action.left J).bound_limit x).trans_eq (one_mul _)

end Projector
end Subthree.Frob
