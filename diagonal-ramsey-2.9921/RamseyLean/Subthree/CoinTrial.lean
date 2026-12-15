import Subthree.CoinVariance

/-! Downward changes of a Bernoulli success parameter.
The endpoint of zero success probability is allowed. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

structure Trial where
  p : ℝ
  pos : 0 < p
  half : p ≤ 1/2

namespace Trial
variable (T : Trial)

lemma miss : 0 < 1-T.p := by linarith only [T.half]

def base : Weights Bool where
  mass b := if b then T.p else 1-T.p
  nonneg b := by cases b; exact T.miss.le; exact T.pos.le
  total := by simp

def ratio (q : ℝ) (b : Bool) := if b then 1-q else 1+T.p*q/(1-T.p)

lemma nn {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ T.ratio q b := by
  cases b
  · exact add_nonneg zero_le_one (div_nonneg (mul_nonneg T.pos.le h0) T.miss.le)
  exact sub_nonneg.mpr h1

lemma mean (q : ℝ) : T.base.mean (T.ratio q) = 1 := by
  simp [Weights.mean,base,ratio]
  have := T.miss
  field_simp
  ring

lemma success (q : ℝ) : hit T.base (T.ratio q) = T.p * (1-q) :=
  by simp [hit,Weights.mean,base,ratio,bit]

lemma sq_mean (q : ℝ) : T.base.mean (fun b => T.ratio q b ^ 2) =
    1 + T.p * q^2 / (1-T.p) := by
  simp [Weights.mean,base,ratio]
  have := T.miss
  field_simp
  ring

lemma sq_success {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    hit T.base (fun b => T.ratio q b ^ 2) ≤
      T.p * T.base.mean (fun b => T.ratio q b ^ 2) := by
  rw [sq_mean]
  simp only [hit,Weights.mean,Fintype.sum_bool,base,bit,ratio,ite_true,
    Bool.false_eq_true,ite_false,one_mul,zero_mul,mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ T.pos.le
  exact (show (1-q)^2 ≤ 1 by nlinarith only [h0,h1]).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg T.pos.le (sq_nonneg _)) T.miss.le))

lemma sq_exp (q : ℝ) : T.base.mean (fun b => T.ratio q b ^ 2) ≤ exp (2*T.p*q^2) := by
  rw [sq_mean,add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  rw [div_le_iff₀ T.miss]
  nlinarith only [mul_le_mul_of_nonneg_right T.half (mul_nonneg T.pos.le (sq_nonneg q))]

end Trial
end Subthree.Coins
