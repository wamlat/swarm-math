import Subthree.RunGaussianWords

/-! For a centred law the single-slot cumulants vanish and the two-slot cumulants are raw moments. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
lemma single_moment (h : GaussianMoments ν H) (s : A → J) (hA : Fintype.card A = 1) :
    rawMoment ν H s = 0 := by
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hA
  have he : monomial H s = H (s a) := by
    funext ω
    unfold monomial
    rw [prod_eq_single a]
    · intro b _ hb; exact (hb (ha b)).elim
    · simp
  rw [rawMoment,he,h.mean]

theorem single_cumulant (h : GaussianMoments ν H) (s : A → J) (hA : Fintype.card A = 1) :
    cumulant ν H s = 0 := by
  have ha : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  rw [cumulant,dite_eq_left ha,single_moment h s hA,sub_eq_self]
  apply sum_eq_zero
  intro q hq
  apply dite_eq_right
  intro hne
  have hsmall := card_block hne
  have hx : Nonempty (Subtype q) := ⟨⟨_,(mem_filter.mp hq).2⟩⟩
  have hp := Fintype.card_pos (α := Subtype q)
  omega

end Subthree.Frob.Loeb
