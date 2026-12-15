import Subthree.ApproximationTrials

/-! Obtain all inputs on one sequence of frames, preserving the limit of the Gram pairing. -/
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

variable {Λ : X → Measure Y} {w : Model.Lists Ω Y} {W : ℕ → Set Y}
  {j : Bool} {r : ℝ} {k s : ℕ}

variable (d : Marked g C ρ P a₀ Λ w W)

theorem Marked.inputs (h : Trials g C ρ P a₀ (Filter.map φ atTop))
    (h' : d.allAt (Filter.map φ atTop)) (hm : Measurable P)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) : Inputs (g ∘ φ) C ρ P a₀ Λ w W :=
  ⟨Moments.basic h.1 rfl hm hp,
    fun j r => Moments.basic (h.2 j r).1 rfl hm hp,
    fun j r => Moments.basic (h.2 j r).2 rfl hm hp,
    fun j r k s => (d.win j r k s).link hp (h' j r k s),d.growth,d.tallies⟩

include d in
theorem Marked.extract (h : Unmarked g C ρ P a₀) (hm : Measurable P)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u))
    {T : Filter ℕ → Prop} (ht : Ultra.Retain T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ T (Filter.map φ atTop) ∧ Inputs (g ∘ φ) C ρ P a₀ Λ w W := by
  obtain ⟨φ,hφ,hT,h₁,h₂⟩ := (ht.and ((h.keep hp).and (d.keep hp))).extract
  exact ⟨φ,hφ,hT,d.inputs h₁ h₂ hm hp⟩

include d in
theorem Marked.pairing (h : Unmarked g C ρ P a₀) (hm : Measurable P)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) (G : ∀ i, Factors (g i))
    (hg : Tendsto (fun i => (G i).pair) U (𝓝 z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => (G (φ i)).pair) atTop (𝓝 z) ∧
      Inputs (g ∘ φ) C ρ P a₀ Λ w W := by
  obtain ⟨φ,hφ,hT,h'⟩ := d.extract h hm hp (Ultra.Retain.limit hg)
  exact ⟨φ,hφ,tendsto_map'_iff.mp hT,h'⟩


end Approximation

end Subthree
