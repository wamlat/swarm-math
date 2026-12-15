import Subthree.PivotScaledLog

/-! Section 31. Limit of the exact normalized log cost along any sequence with bounded eighth moment and convergent entropy. -/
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

theorem Penalty.log_limit (hf : Eighth ν f) (hp : ∀ᶠ i in U, ∀ y, 0 ≤ f i y)
    (ht : Tendsto (fun i => (ν i).mean (fun y =>
      score (ν i) (n i) (ξ i) y * f i y)) U (𝓝 0))
    (hz : Tendsto (fun i => (ν i).mean (f i)) U (𝓝 1))
    (hc : Tendsto (fun i => rowCost (ν i) (f i)) U (𝓝 a)) :
    Tendsto (fun i => logCost (ν i) (r i) (ξ i) (f i)) U (𝓝 (u*a)) := by
  let q := fun i => powered (ν i) (ξ i) (f i) / (ν i).mean (f i)
  have hq : Tendsto (fun i => r i * (q i - 1)) U (𝓝 (u*a)) := by
    have hu := (h.power_limit hf hp ht hc).div hz one_ne_zero
    rw [div_one] at hu
    apply hu.congr'
    filter_upwards [hz.eventually (lt_mem_nhds zero_lt_one)] with i hi
    rw [Pi.div_apply,mul_div_assoc,sub_div,div_self hi.ne']
  obtain ⟨hq',hl⟩ := scaled_log h.pos h.exponent hq
  have he := hl.sub ((hz.log one_ne_zero).const_mul u)
  rw [Real.log_one,mul_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [hp,hz.eventually (lt_mem_nhds zero_lt_one),
    hq'.eventually (lt_mem_nhds zero_lt_one)] with i hi hu hv
  have hh : 0 < powered (ν i) (ξ i) (f i) := by
    simpa only [zero_mul] using ((lt_div_iff₀ hu).mp hv)
  exact (logCost_identity (ν i) (f i) hi hu hh (h.rate i)).symm


end Pivot

end Residual

end Subthree.Frob
