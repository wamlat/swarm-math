import Subthree.LikelihoodPriceComparison

/-! A continuous ramp selects the positive scores with pointwise loss at most its width. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable {v : I → ℝ} {b : Vec I} {T : Matrix I I ℝ}
variable [IsProbabilityMeasure μ] {ε δ C d' : ℝ} {Y : Ω → ℝ}

def ramp (δ x : ℝ) := clipped 1 (x/δ)

lemma ramp_mem (δ x : ℝ) : ramp δ x ∈ Set.Icc (0:ℝ) 1 := clipped_mem zero_le_one _

lemma ramp_zero (hd : 0 < δ) (hx : x ≤ 0) : ramp δ x = 0 :=
  max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hx hd.le))

lemma ramp_one (hd : 0 < δ) (hx : δ ≤ x) : ramp δ x = 1 := by
  rw [ramp,clipped,min_eq_right ((one_le_div hd).mpr hx),max_eq_right zero_le_one]

lemma ramp_score (hd : 0 < δ) (x : ℝ) : max 0 x ≤ ramp δ x * x + δ := by
  rcases le_total x 0 with h|h
  · rw [ramp_zero hd h,max_eq_left h,zero_mul,zero_add]
    exact hd.le
  rw [max_eq_right h]
  rcases le_total δ x with hx|hx
  · rw [ramp_one hd hx,one_mul]
    exact le_add_of_nonneg_right hd.le
  exact le_add_of_nonneg_of_le (mul_nonneg (ramp_mem _ _).1 h) hx

lemma ramp_change (hd : 0 < δ) (x y : ℝ) :
    |ramp δ x - ramp δ y| ≤ |x-y| / δ := by
  apply (abs_max_sub_max_le_max 0 (min (x/δ) 1) 0 (min (y/δ) 1)).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),← sub_div,abs_div,abs_of_pos hd]

end Chaos

end Subthree.Frob.Residual.Retain
