import Subthree.RootedPairing

/-! The difference between two predicted moments is the mean product of both displacements. -/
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

variable (e : ∀ i, I i × J i ≃ K i) (h : HasMoments μ x) (g : HasMoments μ y)
  {P Q : Level W} {t : Q.Label → P.Label}

omit [DecidableEq A] in
lemma perp_joint {v : Rows K} (hv : ∀ z w, ⟪v,join e z w⟫ = 0)
    (ρ : Weights A) (u : A → Rows I) (s : A → Rows J) :
    ⟪v,joint e ρ u s⟫ = 0 := by
  simp only [joint,inner_sum,real_inner_smul_right,hv,mul_zero,sum_const_zero]

lemma displacement (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    prediction e h g Q - prediction e h g P =
      joint e (Q.law μ) (change h t) (change g t) := by
  let v := prediction e h g Q - prediction e h g P -
    joint e (Q.law μ) (change h t) (change g t)
  have hv (z w) : ⟪v,join e z w⟫ = 0 := by
    unfold v
    rw [inner_sub_left,change_test e h g ht,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪v,_⟫ = 0
  rw [inner_sub_right,inner_sub_right,prediction,prediction,perp_joint e hv,
    perp_joint e hv,perp_joint e hv,sub_zero,sub_zero]

def energy (P : Level W) := ‖prediction (squareMap I) h h P‖^2

omit [DecidableEq A] [DecidableEq B] in
lemma self_positive (ρ : Weights A) (σ : Weights B) (u : A → Rows I) (v : B → Rows I) :
    0 ≤ ⟪self ρ u,self σ v⟫ := by
  rw [self,self,joint_inner]
  exact ρ.mean_nonneg fun _ => σ.mean_nonneg fun _ => mul_self_nonneg _

end Subthree.Frob.Tensor.Rooted
