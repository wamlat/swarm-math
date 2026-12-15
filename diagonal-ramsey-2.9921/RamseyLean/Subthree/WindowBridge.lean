import Subthree.SingleBound
import Subthree.Fibres

/-! Conditional target with the change-of-intensity argument proved.
The two remaining obligations concern the graph limit and the marginal
estimates, including the scalar numerical certificates. -/
noncomputable section
namespace Subthree
open Ramsey Real MeasureTheory Filter Compare Poisson
open scoped ENNReal

namespace Poisson
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {b : Budget} {μ : Measure Ω} {B : ℕ → Window Ω M}

/-- No mixed or ordered expectation is part of the certificate. -/
def Certificate (a : Model Ω M) (b : Budget) :=
  b.Pass ∧ (Nonempty (Single a b) ∨ Nonempty (Two a b))

theorem Certificate.upper (c : Certificate a b) (h : Exhausts B a μ)
    (l : ∀ n, Local (B n) a)
    (ha : ∀ n, Background (B n) a μ ∧ ∀ j, Available μ (B n) a j) :
    (∫⁻ z, b.score z ∂μ.map (pair a)) ≤ ENNReal.ofReal (b.P+b.Q) := by
  apply h.compare
  apply Eventually.of_forall
  intro n
  obtain ⟨hb,hp⟩ := ha n
  obtain ⟨hc,hh⟩ := c
  rcases hh with h₁|h₂
  · obtain ⟨e⟩ := h₁
    exact e.paid (l n) hb hp hc
  · obtain ⟨e⟩ := h₂
    exact e.paid (l n) hb hp hc

theorem Certificate.independent_bound [IsProbabilityMeasure μ] (c : Certificate a b)
    (h : Exhausts B a μ) (l : ∀ n, Local (B n) a)
    (ha : ∀ n, Background (B n) a μ ∧ ∀ j, Available μ (B n) a j)
    (hs : Associated (μ.map (pair a))) :
    (∫⁻ z, b.score z ∂independent (μ.map (pair a))) ≤ ENNReal.ofReal (b.P+b.Q) :=
  (b.associated hs).trans (c.upper h l ha)

end Poisson

variable {s : Setting} {P : Plan s} {r : Run P}

namespace Lift
variable (L : Lift r)

/-- In addition to the graph transfer inputs this requires realizing
the tuple lists by finite point configurations, outside independence
and convergence of the compensated sums. -/
structure WithWindows : Prop extends L.Extracted where
  noise : ∀ᵐ u ∂L.ρ, Nonempty (L.Noise u)

/-- Use only the single tests on the chosen type. The proposed
certificate refers to costs, scalar inequalities and, for a single
column, the vanishing blue mark. There is no choice of a new law. -/
def Separation : Prop :=
  ∀ u, L.OnFibre u → (∀ j (t : Ratio), L.a.Ordinary (L.law u) (.single j t.val)) →
    ∃ b, Certificate L.a b ∧ b.Lower L.a (L.law u)

theorem contradiction (h : L.WithWindows) (s : L.Separation) : False := by
  obtain ⟨u,hu,hs,d,hp⟩ := L.select_windows h.toExtracted h.noise
  obtain ⟨b,hb,hl⟩ := s u hu hs
  let _ := hu.2.2.1
  exact (not_lt_of_ge (hb.independent_bound d.limit d.bounded hp hu.2.2.2)) hl

end Lift

/-- This implication has open premises. Its proof does not use
Lift.Intensities, Lift.tests or any hypothesis about a changed law. -/
theorem of_windows
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (extract : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).WithWindows)
    (separate : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Separation) : Conclusion := by
  by_contra hn
  obtain ⟨s,P,hp,⟨r⟩⟩ := counterexample hn
  exact (build P hp r).contradiction (extract P hp r) (separate P hp r)

end Subthree
