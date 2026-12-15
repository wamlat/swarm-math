import Subthree.RankPrice

/-! The upper half of the ball extremum theorem suffices. It is
stated separately from all finite evaluations. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

def Balls (g : Family) : Prop :=
  ∀ d ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ p : Profile,
    Selection p d → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ hm : 0 < m,
      p.price t ≤ m/2 * f (t*(g m hm).theta d) + ε

def Point.Tests (x : Point) (g : Family) (b : Bell) := x.Small g ∧ x.Tail b

theorem Point.paid_of_tests {g : Family} {b : Bell} (h : Balls g)
    (x : Point) (hp : x.p.v ∈ Ioo (0:ℝ) 1) (ht : x.t.v ∈ Ioo (0:ℝ) 1)
    (hc : x.Tests g b) : x.Paid := by
  have hr := x.reduce hp hc.1 hc.2
  refine cost_le x.k.nn ?_
  intro p s
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m,hm,hp'⟩ := h x.p.v hp x.t.v ht p s ε hε
  exact hp'.trans (add_le_add_left (x.price hr hm) _)

lemma at_zero {d : ℝ} (k : Q) : cost d 0 ≤ k.v := by
  refine cost_le k.nn ?_
  intro p _
  simpa [Profile.price,f] using k.nn

end Subthree.Regular
