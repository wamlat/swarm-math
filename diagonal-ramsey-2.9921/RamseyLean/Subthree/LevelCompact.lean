import Subthree.DualCurve

/-! Continuous functions on the support of the level law have
finite integrals. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}

namespace Level
variable (L : Level w)

lemma continuous_int {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) : Integrable f L.law := by
  let upper := fun i => L.z/w i
  have hc : IsCompact (Icc (0:Fin m → ℝ) upper) := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable B ?_
  have hm : ∀ᵐ Y ∂L.law, ∀ i, ‖Y i‖ ≤ upper i := ae_all_iff.mpr L.at_bound
  filter_upwards [L.support,hm] with Y hY hh
  exact hB Y ⟨fun i => (hY.1 i).le,fun i => (le_abs_self _).trans (hh i)⟩

end Level
end Subthree.Regular
