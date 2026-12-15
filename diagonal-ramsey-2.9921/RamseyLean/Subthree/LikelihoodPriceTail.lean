import Subthree.LikelihoodPriceTangent

/-! The missing part of the slope costs at most a geometric factor times squared spectral mass. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}

def priceTail (t : ℝ) (p : ℕ) := t^2 * t^p / (1-t)

lemma priceTail_nn (ht : 0 ≤ t) (hu : t < 1) (p : ℕ) : 0 ≤ priceTail t p :=
  div_nonneg (by positivity) (sub_pos.mpr hu).le

lemma priceTail_zero (ht : 0 ≤ t) (hu : t < 1) :
    Tendsto (priceTail t) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht hu).const_mul (t^2)).div_const (1-t)
  rw [mul_zero,zero_div] at h
  exact h

lemma slope_tail (ht : 0 ≤ t) (hu : t < 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (p : ℕ) :
    t^2*a*(t*a)^p*(a-b) ≤ (1-t*a)*(priceTail t p * a^2) := by
  have hn := ha.1
  have hh := mul_le_of_le_one_right ht ha.2
  have he : (1-t)*priceTail t p = t^2*t^p := mul_div_cancel₀ _ (sub_pos.mpr hu).ne'
  calc
    _ ≤ t^2*a*(t*a)^p*a :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hb) (by positivity)
    _ ≤ t^2*a*t^p*a := by gcongr
    _ = (1-t)*(priceTail t p * a^2) := by rw [← mul_assoc,he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hh _)
      (mul_nonneg (priceTail_nn ht hu p) (sq_nonneg _))

end Chaos

end Subthree.Frob.Residual.Retain
