import Subthree.ApproximationCentered

/-! One filter contains the requirements for every color, every admissible rational, every tuple length and every finite window. -/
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

def Unmarked (g : ℕ → Frame) (C : Codes X) (ρ : Measure X) (P : X → Measure Ω)
    (a₀ : Ramsey.Model Ω Y) :=
  PlainMoments g C ρ P a₀ .both U ∧ ∀ (j : Bool) (r : Ratio),
    PlainMoments g C ρ P a₀ (.mixed j r.val) U ∧ PlainMoments g C ρ P a₀ (.single j r.val) U

theorem Unmarked.keep (h : Unmarked g C ρ P a₀) (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    Ultra.Retain (Trials g C ρ P a₀) :=
  (h.1.moments rfl hp).keep.and (Ultra.Retain.all fun j => Ultra.Retain.all fun r =>
    ((h.2 j r).1.moments rfl hp).keep.and ((h.2 j r).2.moments rfl hp).keep)

structure Marked (g : ℕ → Frame) (C : Codes X) (ρ : Measure X) (P : X → Measure Ω)
    (a₀ : Ramsey.Model Ω Y) (Λ : X → Measure Y) (w : Model.Lists Ω Y) (W : ℕ → Set Y) where
  win : ∀ (j : Bool) (r : Ratio) k s, Window ρ P a₀ Λ w W j r.val k s
  tests : ∀ j r k s, (win j r k s).stages g C
  growth : ∀ k r s, r ≤ s → ∀ ω, ∃ l, (w k s ω).Perm (w k r ω ++ l)
  tallies : ∀ k s, ∀ h : Fin k → Y → ℝ, (∀ i, Measurable (h i)) →
    Measurable (Tally (w k s) (productTest h))

variable (d : Marked g C ρ P a₀ Λ w W)

def Marked.allAt (L : Filter ℕ) :=
  ∀ (j : Bool) (r : Ratio) k s, Moments g C (d.win j r k s).H ρ a₀.colour
    (a₀.ordered j r.val k) (d.win j r k s).κ L

theorem Marked.keep (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    Ultra.Retain d.allAt :=
  Ultra.Retain.all fun j => Ultra.Retain.all fun r => Ultra.Retain.all fun k =>
    Ultra.Retain.all fun s => ((d.win j r k s).moments hp (d.tests j r k s)).keep


end Approximation

end Subthree
