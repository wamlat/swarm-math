import Subthree.LossFactor

/-! Clipping only the local mark value leaves a bounded linear test in the removed score. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

def clipValue (L x : ℝ) := max (-L) (min L x)

lemma clip_value_abs {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    |clipValue L x| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hL) (min_le_left _ _)⟩

lemma clip_pair {L v z : ℝ} (h : |v| + 1 ≤ L) :
    (v - clipValue L z)^2 ≤ (v - z) * (v - clipValue L z) := by
  obtain ⟨hv,hu⟩ := abs_le.mp (show |v| ≤ L - 1 by linarith)
  unfold clipValue
  rcases le_total L z with hz|hz
  · rw [min_eq_left hz,max_eq_right (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ L-v by linarith)]
  rw [min_eq_right hz]
  rcases le_total (-L) z with ht|ht
  · rw [max_eq_right ht,sq]
  rw [max_eq_left ht]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ v+L by linarith)]

lemma clip_test {L v z t : ℝ} (h : |v| + 1 ≤ L) (ht' : t ≤ 1) :
    t * |v-z| ≤ t^2 + (v-z) * (v-clipValue L z) := by
  obtain ⟨hv,hu⟩ := abs_le.mp (show |v| ≤ L - 1 by linarith)
  unfold clipValue
  rcases le_total L z with hz|hz
  · rw [min_eq_left hz,max_eq_right (by linarith),abs_of_nonpos (by linarith)]
    nlinarith only [sq_nonneg t,mul_nonneg (show 0 ≤ z-v by linarith)
      (show 0 ≤ L-v-t by linarith)]
  rw [min_eq_right hz]
  rcases le_total (-L) z with he|he
  · rw [max_eq_right he,← sq]
    nlinarith only [sq_nonneg (t-|v-z|),sq_abs (v-z),sq_nonneg (v-z),sq_nonneg t]
  rw [max_eq_left he,abs_of_nonneg (by linarith)]
  nlinarith only [sq_nonneg t,mul_nonneg (show 0 ≤ v-z by linarith)
    (show 0 ≤ v+L-t by linarith)]

end Subthree.Labels
