import Subthree.ChooseRecord

/-! The numerical record route to the proposed bound. All missing
proofs occur as ordinary hypotheses. The transfer no longer assumes a bound
on the coloured expectation after a change of intensity. -/
noncomputable section
namespace Subthree
open MeasureTheory Marginal

variable {s : Setting} {P : Plan s} {r : Run P}

namespace Lift
variable (L : Lift r)

structure Represented : Prop extends L.WithWindows where
  spectra : ∀ u, L.OnFibre u → Nonempty (Laws L.a (L.law u))

theorem separation_of_records (h : L.Represented) (c : Covered L.a)
    (f : FourierBounds) : L.Separation := by
  intro u hu hp
  let _ := hu.2.2.1
  obtain ⟨d⟩ := h.spectra u hu
  exact c.lower f d hp

theorem excluded (h : L.Represented) (c : Covered L.a) (f : FourierBounds) : False :=
  L.contradiction h.toWithWindows (L.separation_of_records h c f)

end Lift

/-- The 69 independent lower bounds, a construction of the limit on
each listed run and the fee and scalar certificates would suffice for
the strict 2.9921 bound. None of those three inputs is claimed here. -/
theorem of_records (fourier : FourierBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (certify : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Covered (build P hp r).a) : Conclusion := by
  by_contra hn
  obtain ⟨s,P,hp,⟨r⟩⟩ := counterexample hn
  exact (build P hp r).excluded (represent P hp r) (certify P hp r) fourier

end Subthree
