import Subthree.ProjectMaps

/-! Uniformly operator bounded multipliers, with no Frobenius
hypothesis on the multipliers themselves. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

structure Multiplier (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] where
  T : ∀ i, Mats I J i
  C : ℝ
  nn : 0 ≤ C
  bound : ∀ᶠ i in U, Op (T i) C

namespace Multiplier
variable (A : Multiplier I J)

def adj : Multiplier J I where
  T i := (A.T i)ᵀ
  C := A.C
  nn := A.nn
  bound := A.bound.mono fun _ hi => Op.transpose hi A.nn

def left (K : ℕ → Type) [∀ i, Fintype (K i)] : Maps (Mats J K) (Mats I K) where
  A i :=
    { toFun := fun X => A.T i * X
      map_add' := Matrix.mul_add _
      map_smul' := Matrix.mul_smul _ }
  C := A.C
  nn := A.nn
  bound := A.bound.mono fun _ hi X => hi X

def right (K : ℕ → Type) [∀ i, Fintype (K i)] : Maps (Mats K I) (Mats K J) where
  A i :=
    { toFun := fun X => X * A.T i
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun a X => Matrix.smul_mul a X _ }
  C := A.C
  nn := A.nn
  bound := A.bound.mono fun _ hi X => Op.right hi A.nn X

lemma left_ops (x : Space (Mats J K)) (hx : x ∈ ops n J K) :
    (A.left K).lift x ∈ ops n I K := by
  obtain ⟨c,hc,u,rfl,hu⟩ := hx
  rw [Maps.lift_image]
  refine ⟨A.C*c,mul_nonneg A.nn hc,_,rfl,?_⟩
  filter_upwards [hu,A.bound] with i hi hj
  rw [mul_div_assoc]
  exact Op.trans hj A.nn hi

lemma right_ops (x : Space (Mats K I)) (hx : x ∈ ops n K I) :
    (A.right K).lift x ∈ ops n K J := by
  obtain ⟨c,hc,u,rfl,hu⟩ := hx
  rw [Maps.lift_image]
  refine ⟨c*A.C,mul_nonneg hc A.nn,_,rfl,?_⟩
  filter_upwards [hu,A.bound] with i hi hj
  rw [← div_mul_eq_mul_div]
  exact Op.trans hi (div_nonneg hc (Nat.cast_nonneg _)) hj

lemma left_adjoint (x : Space (Mats J K)) (y : Space (Mats I K)) :
    ⟪(A.left K).lift x,y⟫ = ⟪x,(A.adj.left K).lift y⟫ :=
  Maps.adjoints _ _ (Eventually.of_forall fun i X Y => move_left (A.T i) X Y) x y

lemma right_adjoint (x : Space (Mats K I)) (y : Space (Mats K J)) :
    ⟪(A.right K).lift x,y⟫ = ⟪x,(A.adj.right K).lift y⟫ :=
  Maps.adjoints _ _ (Eventually.of_forall fun i X Y => move_right X (A.T i) Y) x y

theorem left_projection (x : Space (Mats J K)) :
    project n ((A.left K).lift x) = (A.left K).lift (project n x) :=
  intertwine _ _ A.left_adjoint A.left_ops A.adj.left_ops x

theorem right_projection (x : Space (Mats K I)) :
    project n ((A.right K).lift x) = (A.right K).lift (project n x) :=
  intertwine _ _ A.right_adjoint A.right_ops A.adj.right_ops x

end Multiplier
end Subthree.Frob
