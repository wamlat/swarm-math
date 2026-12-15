import Subthree.SampleLoss

/-! The average second moment of the tilted densities grows at most as fast as the mean squared length of the predicted rows. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

def lengthFee (m : ℕ) (D b : ℝ) := 2*m + 2 / D^2 * b

lemma length_bound (hv : Family ν v n m D) {b : ℝ}
    (hb : ν.mean (fun y => squareLength (v y)) ≤ b) :
    blend n (fun l => ν.mean fun y => (columns hv l).h y ^ 2) ≤ lengthFee m D b := by
  have hd := hv.constant
  have hn := hv.power
  have he (l : L) (y : V) : (columns hv l).h y ^ 2 ≤ 2 + 2*(n/D)^2 * v y l ^ 2 := by
    have hs := shift_range hv l
    dsimp only [columns]
    nlinarith only [hs.1,hs.2,sq_nonneg (shift ν v n D l - n/D * v y l)]
  apply (blend_le n fun l => ν.mean_mono (he l)).trans
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  rw [blend_add n (fun _ => 2) (fun l => 2*(n/D)^2 * ν.mean (fun y => v y l ^ 2))]
  apply (add_le_add_left (blend_const hv (by norm_num : (0:ℝ) ≤ 2)) _).trans
  rw [mul_comm (m:ℝ),lengthFee]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / D^2))
  unfold blend squareLength
  rw [← mul_sum,mean_fin]
  apply le_of_eq
  field_simp

def baseShift (u : W → L → ℝ) (ν : Weights V) (v : V → L → ℝ) (n : ℕ) (D : ℝ)
    (x : W) := (∑ l, u x l * shift ν v n D l) / n

lemma shift_bound (hf : Family μ u n k C) (hv : Family ν v n m D) (x : W) :
    |baseShift u ν v n D x| ≤ k := by
  have hn := hf.power
  have hp : 0 ≤ baseShift u ν v n D x := div_nonneg
    (sum_nonneg fun _ _ => mul_nonneg (hf.nonneg _ _) (shift_range hv _).1) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hp,baseShift,div_le_iff₀ (by positivity),← Nat.cast_mul]
  exact (sum_le_sum fun l _ => mul_le_of_le_one_right (hf.nonneg x l)
    (shift_range hv l).2).trans (hf.length x)

end Subthree.Labels.Samples
