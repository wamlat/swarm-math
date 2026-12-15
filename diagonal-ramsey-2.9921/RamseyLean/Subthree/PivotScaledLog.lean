import Subthree.PivotPowerLimit

/-! Scaled logarithms converge with the same first variation as the quantity inside the logarithm. -/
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

lemma scaled_log {q : ℕ → ℝ} (hp : ∀ i, 0 < r i) (hr : Tendsto r U atTop)
    (hl : Tendsto (fun i => r i * (q i - 1)) U (𝓝 a)) :
    Tendsto q U (𝓝 1) ∧ Tendsto (fun i => r i * log (q i)) U (𝓝 a) := by
  have hq : Tendsto q U (𝓝 1) := by
    have ht := (hl.div_atTop hr).add_const 1
    rw [zero_add] at ht
    apply ht.congr
    intro i
    rw [mul_div_cancel_left₀ _ (hp i).ne',sub_add_cancel]
  refine ⟨hq,?_⟩
  have ht := hl.div hq one_ne_zero
  rw [div_one] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hl
  · filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with i hi
    have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hi)
    rw [Real.log_inv] at hv
    rw [Pi.div_apply,mul_div_assoc,sub_div,div_self hi.ne',one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv]) (hp i).le
  filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with i hi
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi) (hp i).le


end Pivot

end Residual

end Subthree.Frob
