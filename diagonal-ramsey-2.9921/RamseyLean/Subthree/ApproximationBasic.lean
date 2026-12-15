import Subthree.ApproximationPlain

/-! Passing from finite stages to the basic link for an unmarked test on the selected graphs. -/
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

variable {a₀ : Ramsey.Model Ω Y}

theorem Moments.basic (h : Moments g C unitCodes ρ a₀.colour (a₀.plain m)
    (fun u => trivialLift (P u)) (Filter.map φ atTop))
    (ho : m.ordered = false) (hmeas : Measurable P)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    BasicLink (g ∘ φ) C ρ P a₀ m := by
  refine ⟨unitCodes, h.core ?_ (fun n B _ => seen_meas hmeas _ _ n B) hp,?_⟩
  · filter_upwards [hp] with u hu
    let := trivial_prob (P u)
    infer_instance
  · intro he
    simp [Trial.ordered,Model.plain,ho] at he

theorem PlainMoments.basic (h : PlainMoments g C ρ P a₀ m U)
    (ho : m.ordered = false) (hmeas : Measurable P)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) (T : Filter ℕ → Prop) (ht : Ultra.Retain T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ T (Filter.map φ atTop) ∧ BasicLink (g ∘ φ) C ρ P a₀ m := by
  obtain ⟨φ,hφ,hT,h'⟩ := (ht.and (h.moments ho hp).keep).extract
  exact ⟨φ,hφ,hT,h'.basic ho hmeas hp⟩


end Approximation

end Subthree
