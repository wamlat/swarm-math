import Subthree.ApproximationOrdered

/-! Ordered marked windows before passage to the common subsequence. -/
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

structure Window (ρ : Measure X) (P : X → Measure Ω) (a₀ : Ramsey.Model Ω Y)
    (Λ : X → Measure Y) (w : Model.Lists Ω Y) (W : ℕ → Set Y)
    (j : Bool) (r : ℝ) (k s : ℕ) where
  H : Codes (Fin k → Y)
  κ : X → Measure (Ω × (Fin k → Y))
  measurable : Measurable κ
  laws : ∀ᵐ u ∂ρ, Attached (P u) (w k s) (κ u) ∧
    Integrable (a₀.ordered j r k).raw (P u) ∧
    (∫ ω, (a₀.ordered j r k).raw ω ∂P u) = 0 ∧
    ∃ d : Split (a₀.ordered j r k) (P u) (κ u), d.k = k ∧
      ENNReal.ofReal d.rate ^ k • d.m =
        Measure.pi (fun _ : Fin k => (Λ u).restrict (W s))

variable (d : Window ρ P a₀ Λ w W j r k s)

theorem Window.uncoloured :
    ∀ᵐ u ∂ρ, Uncoloured (a₀.ordered j r k) (P u) (d.κ u) := by
  filter_upwards [d.laws] with u hu
  obtain ⟨_,hi,hz,h',_,_⟩ := hu
  exact ⟨⟨h'⟩,hi,hz⟩

theorem Window.finite (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    ∀ᵐ u ∂ρ, IsFiniteMeasure (d.κ u) := by
  filter_upwards [hp,d.uncoloured] with u hu hv
  obtain ⟨h⟩ := hv.1
  exact split_finite h

theorem Window.link (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u))
    (h : Moments g C d.H ρ a₀.colour (a₀.ordered j r k) d.κ (Filter.map φ atTop)) :
    WindowLink (g ∘ φ) C ρ P a₀ Λ w W j r k s :=
  ⟨d.H,d.κ,h.core (d.finite hp)
    (fun n _ hB => seen_marked d.measurable a₀.colourMeas _ n (d.H.meas hB)) hp,d.laws⟩


end Approximation

end Subthree
