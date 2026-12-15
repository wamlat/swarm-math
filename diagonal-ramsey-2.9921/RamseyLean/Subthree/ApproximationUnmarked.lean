import Subthree.ApproximationUnit

/-! The observable for a single empty mark is the ordinary capped hit on the edge outcome. -/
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

def unmarked (a₀ : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (min ((n:ℝ)+1) (payoff m.which (a₀.colour ω) (a₀.score m ω)))

lemma unmarked_cut (a₀ : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) (ω : Ω) :
    (a₀.plain m).cut a₀.colour n (ω,()) = unmarked a₀ m n ω := by
  simp [Trial.cut,Trial.val,Trial.which,Trial.reduced,Model.plain,unmarked]

lemma unmarked_meas (a₀ : Ramsey.Model Ω Y) (m : Ramsey.Mode) (n : ℕ) :
    Measurable (unmarked a₀ m n) := by
  rw [← funext (unmarked_cut a₀ m n)]
  exact ((a₀.plain m).cut_meas a₀.colourMeas n).comp
    (measurable_id.prodMk measurable_const)

omit [MeasurableSpace X] in
lemma seen_full (a₀ : Ramsey.Model Ω Y) (P : X → Measure Ω) (m : Ramsey.Mode) (n : ℕ) :
    (a₀.plain m).seen a₀.colour (fun u => trivialLift (P u)) n Set.univ =
      fun u => ∫⁻ ω, unmarked a₀ m n ω ∂P u := by
  funext u
  rw [Trial.seen,Set.preimage_univ,Measure.restrict_univ,trivialLift,
    lintegral_map (g := fun ω : Ω => (ω,())) ((a₀.plain m).cut_meas a₀.colourMeas n) (measurable_id.prodMk measurable_const)]
  simp only [unmarked_cut]

lemma seen_meas (hp : Measurable P) (a₀ : Ramsey.Model Ω Y)
    (m : Ramsey.Mode) (n : ℕ) (B : Set Unit) :
    Measurable ((a₀.plain m).seen a₀.colour (fun u => trivialLift (P u)) n B) := by
  rcases unit_event B with rfl|rfl
  · have hz : (a₀.plain m).seen a₀.colour (fun u => trivialLift (P u)) n ∅ =
        fun _ => 0 := by funext u; simp [Trial.seen]
    rw [hz]
    exact measurable_const
  rw [seen_full]
  exact (Measure.measurable_lintegral (unmarked_meas _ _ _)).comp hp


end Approximation

end Subthree
