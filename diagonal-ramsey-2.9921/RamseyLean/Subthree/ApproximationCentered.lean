import Subthree.ApproximationWindow

/-! For ordered tests it suffices to approximate the two unsigned moments with a vanishing signed moment. -/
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

variable (d : Window ρ P a₀ Λ w W j r k s)

def Window.stages (g : ℕ → Frame) (C : Codes X) :=
  ∀ (n : ℕ) (A : Set X), A ∈ C.sets → ∀ B ∈ d.H.sets, ∃ a b : ℝ,
    ENNReal.ofReal a =
      (∫⁻ u in A, (a₀.ordered j r k).seen a₀.colour d.κ n B u ∂ρ) ∧
    ENNReal.ofReal b = (∫⁻ u in A, (d.κ u) (Prod.snd ⁻¹' B) ∂ρ) ∧
    Along g (.deleted j r) (n + 1) (a₀.cost (.deleted j r)) a b 0 U

theorem Window.moments (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) (h : d.stages g C) :
    Moments g C d.H ρ a₀.colour (a₀.ordered j r k) d.κ U := by
  intro n A hA B hB
  rw [correction_zero hp d.uncoloured n A (d.H.meas hB)]
  exact h n A hA B hB

def Basic (g : ℕ → Frame) (C : Codes X) (ρ : Measure X) (P : X → Measure Ω)
    (a₀ : Ramsey.Model Ω Y) (m : Ramsey.Mode) :=
  Moments g C unitCodes ρ a₀.colour (a₀.plain m) (fun u => trivialLift (P u))

def Trials (g : ℕ → Frame) (C : Codes X) (ρ : Measure X) (P : X → Measure Ω)
    (a₀ : Ramsey.Model Ω Y) (L : Filter ℕ) :=
  Basic g C ρ P a₀ .both L ∧ ∀ (j : Bool) (r : Ratio),
    Basic g C ρ P a₀ (.mixed j r.val) L ∧ Basic g C ρ P a₀ (.single j r.val) L


end Approximation

end Subthree
