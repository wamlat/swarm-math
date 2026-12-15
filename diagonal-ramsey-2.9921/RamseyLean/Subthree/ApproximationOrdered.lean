import Subthree.ApproximationBasic

/-! Finite mass, measurability and the vanishing correction for ordered tests. -/
noncomputable section
namespace Subthree
open Real Filter Finset Ultra Ramsey
open scoped Topology

namespace Approximation
variable {g : ℕ → Frame} {m : Ramsey.Mode} {M D a b z : ℝ} {i n : ℕ}

open MeasureTheory
open scoped ENNReal
variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
  {C : Codes X} {H : Codes Y} {ρ : Measure X} {P : X → Measure Ω}
  {χ : Ω → Bool} {t : Trial Ω Y} {κ : X → Measure (Ω × Y)}
  {L : Filter ℕ} {φ : ℕ → ℕ}

lemma split_finite {p : Measure Ω} [IsProbabilityMeasure p] {μ : Measure (Ω × Y)}
    (d : Split t p μ) : IsFiniteMeasure μ := by
  let := d.normalized
  have h := d.mass MeasurableSet.univ
  rw [Set.preimage_univ,show d.m Set.univ = 1 from measure_univ,mul_one] at h
  exact ⟨h.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩

lemma seen_marked (hκ : Measurable κ) (hχ : Measurable χ)
    (t : Trial Ω Y) (n : ℕ) {B : Set Y} (hB : MeasurableSet B) :
    Measurable (t.seen χ κ n B) := by
  have he : t.seen χ κ n B = fun u =>
      ∫⁻ p, (Prod.snd ⁻¹' B).indicator (t.cut χ n) p ∂κ u := by
    funext u
    rw [lintegral_indicator (measurable_snd hB)]
    rfl
  rw [he]
  exact (Measure.measurable_lintegral
    ((t.cut_meas hχ n).indicator (measurable_snd hB))).comp hκ

lemma correction_zero (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u))
    (hu : ∀ᵐ u ∂ρ, Uncoloured t (P u) (κ u))
    (n : ℕ) (A : Set X) {B : Set Y} (hB : MeasurableSet B) :
    (∫ u in A, t.correction ((n:ℝ) + 1) *
        (∫ p in Prod.snd ⁻¹' B, t.reduced p ∂κ u) ∂ρ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hp,ae_restrict_of_ae hu] with u hv hw
  obtain ⟨⟨d⟩,hi,hz⟩ := hw
  rw [(d.insert hB hi hz).centred,mul_zero]
  rfl


end Approximation

end Subthree
