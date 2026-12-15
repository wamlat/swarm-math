import Subthree.PointShiftIntegral

/-! Binomial inversion at minus one determines the weighted probability of each count, including at rate zero. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {X : Ω → ℕ} {w : Ω → ℝ} {b c : ℝ}

def pointWeight (b : ℝ) (r : ℕ) := exp (-b) * (b^r / (r.factorial:ℝ))

def exactAt (r n : ℕ) : ℝ := if n = r then 1 else 0

lemma invert_one (n r : ℕ) :
    ((-1:ℝ)+1)^(n-r) * (n.choose r:ℝ) = exactAt r n := by
  rcases lt_trichotomy n r with h|h|h
  · simp [exactAt,h.ne,Nat.choose_eq_zero_of_lt h]
  · subst n
    simp [exactAt]
  simp [exactAt,h.ne',zero_pow (Nat.sub_ne_zero_of_lt h)]

lemma WeightedMoments.base (h : WeightedMoments μ X w b c) : Integrable w μ := by
  simpa only [Nat.descFactorial_zero,Nat.cast_one,mul_one] using (h 0).1

theorem WeightedMoments.at_value (h : WeightedMoments μ X w b c) (hw : ∀ ω, 0 ≤ w ω)
    (hx : Measurable X) (r : ℕ) :
    Integrable (fun ω => w ω * exactAt r (X ω)) μ ∧
    (∫ ω, w ω * exactAt r (X ω) ∂μ) = c * pointWeight b r := by
  constructor
  · have hm := (measurable_of_countable (exactAt r)).comp hx
    refine h.base.mono' (h.base.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      by_cases he : X ω = r <;> simp [exactAt,he,hw,Real.norm_eq_abs,abs_of_nonneg]
  simpa only [invert_one,seriesValue,neg_one_mul,pointWeight] using h.series hw r (-1)

end Subthree.Poisson
