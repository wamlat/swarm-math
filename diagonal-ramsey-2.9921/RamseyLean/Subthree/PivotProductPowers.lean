import Subthree.PivotPowers

/-! All fixed even moments of factors give all fixed even moments of the product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

open Observe
variable {k : ℕ} {f : Fin k → ∀ i, W i → V i → ℝ}
  {a₀ b₀ : Fin k → ∀ i, V i → Vec (W i)}

def Powers (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i)) (T : ∀ i, W i → V i → ℝ) :=
  ∀ p : ℕ, Bounded fun i => powerAvg (μ i) (ν i) (T i) p

variable {T : ∀ i, W i → V i → ℝ}

lemma Powers.uniform (h : ∀ᶠ i in U, ∀ w y, |T i w y| ≤ B)
    (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i)) : Powers μ ν T := by
  intro p
  refine ⟨B^(2*p),?_⟩
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (power_nn _ _ _ _)]
  apply (μ i).mean_le
  intro w
  refine (ν i).mean_le fun y => ?_
  rw [← (even_two_mul _).pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hi w y) _

lemma Powers.columns (h : Powers μ ν T) :
    AllMoments ν (fun i => column (μ i) (T i)) := by
  intro p
  exact MomentBound.of_majorant (Bounded.add (of_limit (tendsto_const_nhds (x := (1:ℝ)))) (h p))
    (.of_forall fun i => power_column _ _ _ _)

lemma product_powers (hf : ∀ a, Powers μ ν (f a)) :
    Powers (fun i => draws k (μ i)) ν (fun i => product fun a => f a i) := by
  induction k with
  | zero =>
    intro p
    simp only [powerAvg,product,Finset.univ_eq_empty,prod_empty,one_pow,Weights.mean_const]
    exact of_limit tendsto_const_nhds
  | succ k ih =>
    intro p
    have ht := ih (f := fun a => f a.succ) (fun a => hf a.succ)
    apply (Bounded.add (hf 0 (2*p)) (ht (2*p))).mono
    filter_upwards with i
    rw [abs_of_nonneg (power_nn _ _ _ _)]
    exact power_succ _ _ _ _


end Pivot

end Residual

end Subthree.Frob
