import Subthree.ApproximationUnmarked

/-! Only two limiting numbers per type event and cap are needed for the unmarked tests. -/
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

lemma unit_mass (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) (A : Set X) :
    (∫⁻ u in A, trivialLift (P u) (Prod.snd ⁻¹' (Set.univ : Set Unit)) ∂ρ) = ρ A := by
  rw [Set.preimage_univ]
  calc
    _ = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂ρ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hp] with u hu
        let := trivial_prob (P u)
        exact measure_univ
    _ = _ := by simp

def PlainMoments (g : ℕ → Frame) (C : Codes X) (ρ : Measure X) (P : X → Measure Ω)
    (a₀ : Ramsey.Model Ω Y) (m : Ramsey.Mode) (L : Filter ℕ) :=
  ∀ (n : ℕ) (A : Set X), A ∈ C.sets → ∃ a b : ℝ,
    ENNReal.ofReal a = (∫⁻ u in A, ∫⁻ ω, unmarked a₀ m n ω ∂P u ∂ρ) ∧
    ENNReal.ofReal b = ρ A ∧ Along g m (n + 1) (a₀.cost m) a b 0 L

theorem PlainMoments.moments (h : PlainMoments g C ρ P a₀ m L)
    (ho : m.ordered = false) (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    Moments g C unitCodes ρ a₀.colour (a₀.plain m) (fun u => trivialLift (P u)) L := by
  intro n A hA B _
  have hz : (a₀.plain m).correction ((n:ℝ)+1) = 0 := by
    simp [Trial.correction,Trial.ordered,Model.plain,ho]
  simp only [hz,zero_mul,integral_zero]
  rcases unit_event B with rfl|rfl
  · refine ⟨0,0,?_,?_,empty_along _ _ _ _ _⟩
    · simp [Trial.seen]
    simp
  rw [seen_full,unit_mass hp A]
  exact h n A hA


end Approximation

end Subthree
