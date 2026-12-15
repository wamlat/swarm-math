import Subthree.SignalSharp

/-! The bound vanishes on first letting the power grow and then
letting the threshold tend to zero. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

open Filter
open scoped Topology

theorem negative_limit (k : ℕ) (b C : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (k * negCost b C n)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun n : ℕ => log n ^ 2 / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hn
  have hh := ((hn.const_div_atTop (2*b^2)).add
    (hl.const_mul ((2*b*C)^2))).const_mul ((k:ℝ)*4)
  rw [mul_zero,add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  unfold negCost
  simp only [div_eq_mul_inv]
  ring

theorem sharp_limit (k m : ℕ) (b B C D δ : ℝ) :
    Tendsto (fun n => sharpCost n k m b B C D δ) atTop (𝓝 (smallCost k m b B δ)) := by
  simpa only [sharpCost,add_zero] using
    ((negative_limit k b C).const_add (smallCost k m b B δ)).add (negative_limit m b D)

lemma move_log (δ : ℝ) : δ * log (1 + 2/δ^2) = δ * log (δ^2+2) - 2 * (δ * log δ) := by
  by_cases h : δ = 0
  · simp [h]
  have he : 1 + 2 / δ^2 = (δ^2 + 2) / δ^2 := by field_simp
  rw [he,Real.log_div (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

theorem small_limit (k m : ℕ) (b B : ℝ) :
    Tendsto (smallCost k m b B) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun δ : ℝ =>
      k*b*((2+B*m)*δ + (δ * log (δ^2+2) - 2*(δ*log δ)))) := by
    have hc := Real.continuous_mul_log
    have hl : Continuous (fun δ : ℝ => log (δ^2+2)) :=
      (by fun_prop : Continuous (fun δ : ℝ => δ^2+2)).log (by intro δ; positivity)
    exact (((continuous_id.const_mul _).add
      ((continuous_id.mul hl).sub (hc.const_mul _))).const_mul _)
  have e : smallCost k m b B = fun δ : ℝ =>
      k*b*((2+B*m)*δ + (δ * log (δ^2+2) - 2*(δ*log δ))) := by
    funext δ
    rw [smallCost,← move_log]
    ring
  rw [e]
  simpa using hc.tendsto 0

end Subthree.Labels
