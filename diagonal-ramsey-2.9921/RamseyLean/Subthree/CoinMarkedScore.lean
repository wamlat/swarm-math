import Subthree.CoinScore

/-! Imposing a single success changes the expected score by at most
the coefficient of that coordinate. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

lemma score_one (hn : ∀ i b, 0 ≤ h i b) (hw : ∀ i, 0 ≤ w i)
    (hp : 0 ≤ p) (l : I) (he : ∀ i, l ≠ i → hit β (h i) ≤ p * β.mean (h i)) :
    (law β I).mean (fun z => score p w z * joint h z) ≤
      (1+w l) * (law β I).mean (joint h) := by
  have hx (i : I) : w i * (law β I).mean (fun z => bit (z i) * joint h z) ≤
      w i * p * (law β I).mean (joint h) + if l = i then w i * (law β I).mean (joint h) else 0 := by
    simp only [← joint_mark,mul_assoc]
    by_cases e : l = i
    · rw [ite_eq_left e]
      have hv : (law β I).mean (joint (mark h i)) ≤ 1 * (law β I).mean (joint h) :=
        mark_le hn (by rw [one_mul]; exact mark_trivial (hn i))
      rw [one_mul] at hv
      exact (mul_le_mul_of_nonneg_left hv (hw i)).trans (le_add_of_nonneg_left
        (mul_nonneg (hw i) (mul_nonneg hp ((law β I).mean_nonneg (joint_nn hn)))))
    rw [ite_eq_right e,add_zero]
    exact mul_le_mul_of_nonneg_left (mark_le hn (he i e)) (hw i)
  rw [score_mean]
  apply (add_le_add le_rfl (sum_le_sum (s := univ) (fun i _ => hx i))).trans_eq
  rw [sum_add_distrib,Fintype.sum_ite_eq]
  simp only [← sum_mul]
  ring

lemma score_mark (hn : ∀ i b, 0 ≤ h i b) (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p)
    (he : ∀ i, hit β (h i) ≤ p * β.mean (h i)) (l : I) :
    (law β I).mean (fun z => bit (z l) * (score p w z * joint h z)) ≤
      (1+w l) * (law β I).mean (fun z => bit (z l) * joint h z) := by
  have e (z : I → Bool) : bit (z l) * (score p w z * joint h z) =
      score p w z * joint (mark h l) z := by rw [joint_mark,mul_left_comm]
  simp only [e,← joint_mark]
  apply score_one (mark_nn hn l) hw hp
  intro i hi
  have hm : mark h l i = h i := by funext b; simp only [mark,hi,ite_false]
  rw [hm]
  exact he i

end Subthree.Coins
