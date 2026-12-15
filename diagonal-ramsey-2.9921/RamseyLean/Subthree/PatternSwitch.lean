import Subthree.PatternEnvelope

/-! One-sided signed control with a leading term linear in the actual mass of the column multiplier. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

theorem switching {T : Z → V → ℝ} (hp : 0 < P) (hk : 0 ≤ K)
    (ht : ∀ z, Ent.Upper ν (T z) P a) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) K)
    (label : V → Z) (t : ℝ) :
    ν.mean (fun y => g y * T (label y) y) ≤
      P*((a+t)*ν.mean g + (K*exp (-t))*Fintype.card Z) := by
  have hi (y : V) : g y * T (label y) y ≤
      P*((a+t)*g y + (K*exp (-t))*envelope T P a y) := by
    apply (mul_le_mul_of_nonneg_left (envelope_point hp T (label y) y a t) (hg y).1).trans
    rw [mul_left_comm,mul_add,mul_comm (g y) (a+t),← mul_assoc (g y)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hn : 0 ≤ envelope T P a y := sum_nonneg fun _ _ => (exp_pos _).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hg y).2 (exp_pos _).le) hn)
  apply (ν.mean_mono hi).trans
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (envelope_mean ht) (by positivity))) hp.le


end Pattern

end Subthree
