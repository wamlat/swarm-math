import Subthree.BallPrice
import Subthree.RateAudit

/-! The regular fee inputs to the table now have an explicit
description in one real variable at a time. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

def Tests (g : Family) (b : Bell) : Prop :=
  (∀ i < 1000, ∀ j < 100, 0 < Tariff.raw rates i j →
    (Tariff.point rates i j).Tests g b) ∧
  ∀ x ∈ singles, x.Tests g b

theorem checked_fees {g : Family} {b : Bell} (h : Balls g)
    (hc : Tests g b) : Fees cost := by
  apply fees
  · intro i hi j hj hz
    have ip : 0 < i := by
      by_contra! bad
      have e : i = 0 := by omega
      rw [e,Tariff.raw,show rates 0 = 0 by rfl,slot] at hz
      simp at hz
    by_cases jp : j = 0
    · subst j
      unfold Point.Paid
      change cost _ (scaled 0 100).v ≤ _
      rw [scaled_eq,Nat.cast_zero,zero_div]
      exact at_zero _
    refine Point.paid_of_tests h _ ?_ ?_ (hc.1 i hi j hj hz)
    · change (scaled i 1000).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    · change (scaled j 100).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      have jp' := Nat.pos_of_ne_zero jp
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hj)⟩
  · intro x hx
    obtain ⟨hp,hp',ht,ht'⟩ := x.range (single_range x hx)
    exact x.paid_of_tests h ⟨hp,hp'⟩ ⟨ht,ht'⟩ (hc.2 x hx)

end Subthree.Regular

namespace Subthree
open Regular Numeric Marginal

theorem of_rank_tests (fourier : FourierBounds) {g : Family} {b : Bell}
    (ball : Balls g) (tests : Tests g b)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_fees fourier cost scales (checked_fees ball tests) build represent uses

end Subthree
