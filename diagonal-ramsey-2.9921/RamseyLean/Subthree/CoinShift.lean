import Subthree.CoinTrial

/-! Explicit first and second moments of the joint test. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

namespace Trial
variable (T : Trial)

def shift (q : I → ℝ) := joint (fun i => T.ratio (q i))

variable {q : I → ℝ}

omit [DecidableEq I] in
lemma shift_nn (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (z : I → Bool) :
    0 ≤ T.shift q z := joint_nn (fun i => T.nn (h0 i) (h1 i)) z

lemma shift_mean (q : I → ℝ) : (law T.base I).mean (T.shift q) = 1 := by
  rw [shift,mean_joint]
  simp only [mean,prod_const_one]

lemma first (w q : I → ℝ) :
    (law T.base I).mean (fun z => score T.p w z * T.shift q z) =
      1 - ∑ i, w i * T.p * q i :=
  score_eq (h := fun i => T.ratio (q i)) (q := q)
    (fun i => by rw [T.mean,T.success,mul_one]) (T.shift_mean q) w

lemma second (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i*T.p ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i, w i ≤ B) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    (law T.base I).mean (fun z => (score T.p w z * T.shift q z)^2) ≤
      (1+B) * exp (∑ i, 2*T.p*q i ^ 2) := by
  let H (i : I) (b : Bool) := T.ratio (q i) b ^ 2
  have eq (z : I → Bool) : (score T.p w z * T.shift q z)^2 =
      score T.p w z ^ 2 * joint H z := by
    rw [mul_pow]
    simp only [shift,joint,H,prod_pow]
  simp only [eq]
  have hn : ∀ i b, 0 ≤ H i b := fun _ _ => sq_nonneg _
  apply (score_sq hn hw ht T.pos.le hB hb (fun i => T.sq_success (h0 i) (h1 i))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mean_joint,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => T.base.mean_nonneg (hn i)) (fun i _ => T.sq_exp _)

end Trial
end Subthree.Coins
