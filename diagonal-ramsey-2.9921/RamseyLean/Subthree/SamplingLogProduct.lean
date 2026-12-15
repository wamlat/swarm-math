import Subthree.WitnessColumnMean

/-! Sum the marked logarithmic contributions with no positivity condition on the factors. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

lemma xlog_product (a : ℝ) (ha : a = 0 ∨ a = 1) (f : Fin k → ℝ) :
    Ent.xlog (a * ∏ r, f r) = ∑ r, (a * ∏ t, f t) * log (f r) := by
  rcases ha with h|h
  · simp [h,Ent.xlog_zero]
  rw [h,one_mul,← mul_sum]
  by_cases he : ∏ r, f r = 0
  · rw [he,Ent.xlog_zero,zero_mul]
  have hn : ∀ r ∈ (univ : Finset (Fin k)), f r ≠ 0 := prod_ne_zero_iff.mp he
  rw [Ent.xlog,Real.log_prod hn]

lemma close_sum {f : Fin k → ℝ} (h : ∀ r, |f r - a| ≤ ε) :
    |(∑ r, f r) - k*a| ≤ k*ε := by
  have he : (k:ℝ)*a = ∑ _r : Fin k, a := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun r _ => h r)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]


end Sampling

end Subthree
