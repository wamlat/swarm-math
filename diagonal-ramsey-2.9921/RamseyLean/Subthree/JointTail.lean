import Subthree.JointDegree

/-! A uniform upper tail bound for the product of two short label sums
on the same row. This allows the total of the exceptional joint
frequencies to be controlled directly. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

def leftRate (C : ℝ) := speed C/2
def rightRate (D : ℝ) := speed D/4
def fee (C D t : ℝ) := exp (-(rightRate D * t))/(leftRate C*rightRate D)

lemma fee_pos (hc : 0 < C) (hd : 0 < D) (t : ℝ) : 0 < fee C D t := by
  have hc' := speed_pos hc
  have hd' := speed_pos hd
  unfold fee leftRate rightRate
  positivity

lemma product_excess {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hc : 0 < C) (hd : 0 < D) :
    x*y ≤ t*x + fee C D t * (exp (speed C*x) + exp (speed D*y)) := by
  let a := leftRate C
  let b := rightRate D
  have ha : 0 < a := div_pos (speed_pos hc) (by norm_num)
  have hb : 0 < b := div_pos (speed_pos hd) (by norm_num)
  have hfee := fee_pos hc hd t
  rcases le_total y t with hl|hl
  · exact (mul_comm x y).trans_le ((mul_le_mul_of_nonneg_right hl hx).trans
      (le_add_of_nonneg_right (by positivity)))
  apply le_add_of_nonneg_of_le (mul_nonneg ht hx)
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (mul_pos ha hb)]
  have he : x*y*(a*b) ≤ exp (a*x+b*y) := by
    rw [exp_add,mul_comm (x*y),mul_mul_mul_comm]
    exact mul_le_mul (by linarith only [add_one_le_exp (a*x)])
      (by linarith only [add_one_le_exp (b*y)]) (mul_nonneg hb.le hy) (exp_pos _).le
  apply he.trans
  rw [mul_add,← exp_add,← exp_add]
  have h₁ : speed C = 2*a := by unfold a leftRate; ring
  have h₂ : speed D = 4*b := by unfold b rightRate; ring
  rw [h₁,h₂]
  change exp (a*x+b*y) ≤ exp (-(b*t)+2*a*x) + exp (-(b*t)+4*b*y)
  have hh := mul_le_mul_of_nonneg_left hl hb.le
  rcases le_total (a*x) (2*b*y) with h|h
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [exp_le_exp]
    linarith only [h,hh]
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  rw [exp_le_exp]
  linarith only [h,hh]

variable [Fintype I] [Fintype J]

theorem Family.batch (hf : Family μ f n k C) (hh : Family μ h n m D)
    {S : Finset I} {T : Finset J} (hs : S.card ≤ n) (ht : T.card ≤ n)
    {t : ℝ} (ht' : 0 ≤ t) :
    μ.mean (fun i => partialSum f S i * partialSum h T i) ≤
      t * (S.card*(C/n)) + fee C D t * 10 := by
  have he := μ.mean_mono (fun i => product_excess (ps_nn hf.nonneg S i)
    (ps_nn hh.nonneg T i) ht' hf.constant hh.constant)
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale,Weights.mean_add] at he
  apply he.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ht'
    unfold partialSum
    rw [mean_fin]
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul (fun l => μ.mean (fun i => f i l))
      (C/n) (fun l _ => hf.rare l)
  apply mul_le_mul_of_nonneg_left _ (fee_pos hf.constant hh.constant t).le
  linarith only [hf.tails.exponential hf.nonneg hf.constant hs,
    hh.tails.exponential hh.nonneg hh.constant ht]

end Labels
end Subthree
