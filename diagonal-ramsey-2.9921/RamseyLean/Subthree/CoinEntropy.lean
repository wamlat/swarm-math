import Subthree.CoinShift

/-! The logarithmic loss depends on the largest coefficient and the
total squared displacement. It is independent of the number of bits. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

namespace Trial
variable (T : Trial)

lemma entropy (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i*T.p ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i, w i ≤ B) {q : I → ℝ}
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    (law T.base I).mean (fun z => xlog (score T.p w z * T.shift q z)) ≤
      (log (1+B) + ∑ i, 2*T.p*q i ^ 2) + 1 := by
  apply xlog_second
  · exact fun z => mul_nonneg (score_nn hw ht z) (T.shift_nn h0 h1 z)
  · exact add_nonneg (Real.log_nonneg (le_add_of_nonneg_right hB))
      (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) T.pos.le) (sq_nonneg _))
  · rw [T.first]
    exact sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) T.pos.le) (h0 i))
  rw [Real.exp_add,Real.exp_log (by positivity)]
  exact T.second hw ht hB hb h0 h1

end Trial
end Subthree.Coins

namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {a : W → Z → ℝ} {d : V → Z → ℝ}

theorem ProductBound.auxiliary (h : ProductBound μ ν L b) (γ : Weights Z)
    (ha : ∀ i z, 0 ≤ a i z) (hd : ∀ y z, 0 ≤ d y z) {t : V → ℝ}
    (ht : ∀ i y, γ.mean (fun z => xlog (a i z * d y z)) ≤ t y) :
    μ.mean (fun i => ν.mean (fun y => L i y * γ.mean (fun z => a i z * d y z))) ≤
      b * (1+ν.mean t) := by
  apply (h.joint γ ha hd).trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have hn := xlog_line (μ.mean_nonneg fun i =>
    ν.mean_nonneg fun y => γ.mean_nonneg fun z => mul_nonneg (ha i z) (hd y z)) 0
  rw [exp_zero,zero_mul,sub_zero] at hn
  have hh := μ.mean_le (fun i => ν.mean_mono (ht i))
  linarith only [hn,hh]

end Subthree.Ent
