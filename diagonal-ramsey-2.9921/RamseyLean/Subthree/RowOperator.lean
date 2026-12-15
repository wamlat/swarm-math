import Subthree.SupportAction

/-! Pair a bounded row operator with a projected product by acting
on the rectangular vector of the second generator. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

structure RowOp (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ → ℕ) extends Multiplier I I where
  hs : Controlled (fun i => (n i:ℝ)⁻¹ • T i)

namespace RowOp
variable (D : RowOp I n)

def rep : Seq (Mats I I) := Ultra.Seq.mk _ D.hs
def elem := image D.rep

lemma bounded : D.elem ∈ ops n I I := by
  refine ⟨D.C,D.nn,D.rep,rfl,?_⟩
  filter_upwards [D.bound] with i hi
  intro _ _ X
  have h := Op.smul hi (n i:ℝ)⁻¹ X
  rw [abs_of_nonneg (by positivity : 0 ≤ (n i:ℝ)⁻¹),← div_eq_inv_mul] at h
  exact h

def act (J : ℕ → Type) [∀ i, Fintype (J i)] := (D.left J).lift

lemma pair (X Y : Generator I J n) :
    ⟪project n (image (X.pair Y)),D.elem⟫ = ⟪X.elem,D.act J Y.elem⟫ := by
  rw [project_inner,project_ops D.bounded,act,Generator.elem,Generator.elem,Maps.lift_image]
  apply tendsto_nhds_unique _ (image_inner X.vector _)
  apply (image_inner (X.pair Y) D.rep).congr'
  refine Eventually.of_forall fun i => ?_
  change ⟪X.T i * (Y.T i)ᵀ,(n i:ℝ)⁻¹ • D.T i⟫ =
    ⟪(√(n i:ℝ))⁻¹ • X.T i,D.T i * ((√(n i:ℝ))⁻¹ • Y.T i)⟫
  rw [real_inner_smul_right,move_right,Matrix.transpose_transpose,Matrix.mul_smul,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← _root_.mul_inv_rev,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

def times (E : Projector I) : RowOp I n where
  T i := D.T i * E.P i
  C := D.C
  nn := D.nn
  bound := by
    filter_upwards [D.bound] with i hi
    intro K _ X
    simpa only [mul_one] using Op.trans hi D.nn (E.proj i).bound X
  hs := by
    obtain ⟨c,hc⟩ := D.hs.bound
    apply Controlled.of_bound (C := c)
    filter_upwards [hc] with i hi
    rw [← Matrix.smul_mul]
    exact (Op.right (E.proj i).bound zero_le_one _).trans ((one_mul _).trans_le hi)

lemma times_elem (E : Projector I) : (D.times E).elem = E.right I D.elem := by
  rw [elem,elem,Projector.right,Maps.lift_image]
  exact congrArg Ultra.image (Ultra.Seq.ext fun i => (Matrix.smul_mul _ _ _).symm)

lemma times_act (E : Projector I) (x : Space (Mats I J)) :
    (D.times E).act J x = D.act J (E.left J x) := by
  obtain ⟨u,rfl⟩ := representative x
  rw [act,act,Projector.left,Maps.lift_image,Maps.lift_image,Maps.lift_image]
  exact congrArg Ultra.image (Ultra.Seq.ext fun i => Matrix.mul_assoc (D.T i) (E.P i) (u.val i))

end RowOp
end Subthree.Frob
