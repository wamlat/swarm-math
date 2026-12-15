import Subthree.CoinMarginal

/-! The nonnegative row test is an affine statistic of the bits. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

def score (p : ℝ) (w : I → ℝ) (z : I → Bool) :=
  (1 - ∑ i, w i * p) + ∑ i, w i * bit (z i)

omit [DecidableEq I] in
lemma score_nn (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i * p ≤ 1) (z : I → Bool) :
    0 ≤ score p w z :=
  add_nonneg (sub_nonneg.mpr ht) (sum_nonneg fun i _ => mul_nonneg (hw i) (bit_nn _))

lemma score_mean (β : Weights Bool) (p : ℝ) (w : I → ℝ) (D : (I → Bool) → ℝ) :
    (law β I).mean (fun z => score p w z * D z) =
      (1-∑ i, w i*p) * (law β I).mean D +
        ∑ i, w i * (law β I).mean (fun z => bit (z i) * D z) := by
  simp only [score,add_mul,sum_mul,mul_assoc,Weights.mean_add,
    Labels.mean_fin,Weights.mean_scale]

lemma score_eq {q : I → ℝ} (he : ∀ i, hit β (h i) = p * (1-q i) * β.mean (h i))
    (ht : (law β I).mean (joint h) = 1) (w : I → ℝ) :
    (law β I).mean (fun z => score p w z * joint h z) =
      1 - ∑ i, w i * p * q i := by
  rw [score_mean,ht,mul_one]
  have hx (i : I) : (law β I).mean (fun z => bit (z i) * joint h z) = p * (1-q i) := by
    simp only [← joint_mark,mark_eq (he i),ht,mul_one]
  simp only [hx,← mul_assoc,mul_sub,mul_one,sum_sub_distrib]
  ring

lemma score_le (hn : ∀ i b, 0 ≤ h i b) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, hit β (h i) ≤ p * β.mean (h i)) :
    (law β I).mean (fun z => score p w z * joint h z) ≤ (law β I).mean (joint h) := by
  have hx (i : I) : w i * (law β I).mean (fun z => bit (z i) * joint h z) ≤
      w i * p * (law β I).mean (joint h) := by
    simp only [← joint_mark,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mark_le hn (he i)) (hw i)
  rw [score_mean]
  apply (add_le_add le_rfl (sum_le_sum (s := univ) (fun i _ => hx i))).trans_eq
  simp only [← sum_mul]
  ring

end Subthree.Coins
