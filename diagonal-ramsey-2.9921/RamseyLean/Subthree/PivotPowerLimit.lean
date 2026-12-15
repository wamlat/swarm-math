import Subthree.PivotEighth

/-! Limit of the first variation of the power sum before division by the random mass. -/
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

open Ent Tails
variable {r ξ : ℕ → ℝ} {u : ℝ} {f g : ∀ i, V i → ℝ}

variable (h : Penalty ν n r ξ u)
include h

lemma Penalty.error (hf : Eighth ν f) (hp : ∀ᶠ i in U, ∀ y, 0 ≤ f i y) :
    Tendsto (fun i => r i * (powered (ν i) (ξ i) (f i) -
      ((ν i).escort (1+ξ i)).mean (f i)) -
        u*rowCost ((ν i).escort (1+ξ i)) (f i)) U (𝓝 0) := by
  have ht := (h.small.const_mul (24*u)).mul ((hf.escort h).converges.const_add 1)
  rw [mul_zero,zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [hp,h.small.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  have he := powered_bound (ν i) (f i) hi (h.nonneg i) hi'.le
  have hs := mul_le_mul_of_nonneg_left he (h.pos i).le
  rw [← abs_of_pos (h.pos i),← abs_mul,abs_of_pos (h.pos i)] at hs
  rw [← h.rate i, mul_assoc (r i) (ξ i), ← mul_sub]
  apply hs.trans_eq
  ring

lemma Penalty.power_limit (hf : Eighth ν f) (hp : ∀ᶠ i in U, ∀ y, 0 ≤ f i y)
    (ht : Tendsto (fun i => (ν i).mean (fun y =>
      score (ν i) (n i) (ξ i) y * f i y)) U (𝓝 0))
    (hc : Tendsto (fun i => rowCost (ν i) (f i)) U (𝓝 a)) :
    Tendsto (fun i => r i * (powered (ν i) (ξ i) (f i) - (ν i).mean (f i)))
      U (𝓝 (u*a)) := by
  have hg := (h.transfer hf.entropy).add hc
  unfold rowCost at hg
  simp only [sub_add_cancel,zero_add] at hg
  have he := ((h.error hf hp).add (hg.const_mul u)).add (h.shift ht)
  rw [zero_add,add_zero] at he
  apply he.congr
  intro i
  unfold rowCost
  ring


end Pivot

end Residual

end Subthree.Frob
