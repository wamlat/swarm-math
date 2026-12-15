import Subthree.CoinMarkedScore

/-! Second moment by expanding just one copy of the score. Each term
of the expansion involves either the original law or one forced bit. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

theorem score_sq (hn : ∀ i b, 0 ≤ h i b) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i*p ≤ 1) (hp : 0 ≤ p) (hB : 0 ≤ B) (hb : ∀ i, w i ≤ B)
    (he : ∀ i, hit β (h i) ≤ p * β.mean (h i)) :
    (law β I).mean (fun z => score p w z ^ 2 * joint h z) ≤
      (1+B) * (law β I).mean (joint h) := by
  have hl := score_le hn hw he
  have hq : (law β I).mean (fun z => score p w z * joint h z) ≤
      (1+B) * (law β I).mean (joint h) :=
    hl.trans (le_mul_of_one_le_left ((law β I).mean_nonneg (joint_nn hn))
      (le_add_of_nonneg_right hB))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+B by positivity))
  simp only [sq,mul_assoc]
  rw [score_mean β p w (fun z => score p w z * joint h z),score_mean β p w (joint h),
    mul_add (1+B),mul_sum (a := 1+B)]
  apply add_le_add
  · rw [mul_left_comm (1+B)]
    rw [score_mean] at hq
    exact mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht)
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (1+B)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact (score_mark hn hw hp he i).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (hb i) _) ((law β I).mean_nonneg
      (fun z => mul_nonneg (bit_nn _) (joint_nn hn z))))

end Subthree.Coins
