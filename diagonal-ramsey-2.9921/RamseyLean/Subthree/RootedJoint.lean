import Subthree.RootedProduct

/-! The inner product of two averaged outer products is a rectangular Gram average. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

abbrev Rows (I : ℕ → Type) [∀ i, Fintype (I i)] := Space (Cols I)

variable (e : ∀ i, I i × J i ≃ K i)

def joint (ρ : Weights A) (u : A → Rows I) (v : A → Rows J) :=
  ∑ a, ρ.mass a • join e (u a) (v a)

omit [DecidableEq A] in
lemma joint_test (ρ : Weights A) (u : A → Rows I) (v : A → Rows J)
    (z : Rows I) (t : Rows J) :
    ⟪joint e ρ u v,join e z t⟫ = ρ.mean fun a => ⟪u a,z⟫ * ⟪v a,t⟫ := by
  simp only [joint,sum_inner,real_inner_smul_left,join_inner,Weights.mean]

omit [DecidableEq A] [DecidableEq B] in
lemma joint_inner (ρ : Weights A) (σ : Weights B) (u : A → Rows I) (v : A → Rows J)
    (s : B → Rows I) (t : B → Rows J) :
    ⟪joint e ρ u v,joint e σ s t⟫ =
      ρ.mean fun a => σ.mean fun b => ⟪u a,s b⟫ * ⟪v a,t b⟫ := by
  simp only [joint,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    join_inner,Weights.mean]
  rw [sum_comm]
  simp only [mul_sum,mul_left_comm]

abbrev squareMap (I : ℕ → Type) (i : ℕ) := Equiv.refl (I i × I i)

def self (ρ : Weights A) (u : A → Rows I) := joint (squareMap I) ρ u u

omit [DecidableEq A] in
lemma joint_bound (ρ : Weights A) (u : A → Rows I) (v : A → Rows J) :
    ‖joint e ρ u v‖^2 ≤ ‖self ρ u‖^2 + ‖self ρ v‖^2 := by
  unfold self
  simp only [← real_inner_self_eq_norm_sq,joint_inner,← Weights.mean_add]
  apply ρ.mean_mono
  intro a
  apply ρ.mean_mono
  intro b
  nlinarith [sq_nonneg ⟪u a,u b⟫,sq_nonneg ⟪v a,v b⟫,sq_nonneg (⟪u a,u b⟫-⟪v a,v b⟫)]

end Subthree.Frob.Tensor.Rooted
