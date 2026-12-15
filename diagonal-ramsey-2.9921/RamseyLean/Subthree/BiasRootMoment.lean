import Subthree.BiasBinomial

/-! Rooting the moment identity at a count slot gives exactly the two binomial convolutions. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]
variable {s : A → Bool} {r n : ℕ}

variable {p : A → Prop} {D : Finset (Fin r)} {U : Finset (Fin n)}

lemma piece (h : MomentLaw ν (couple N Z)) (D : Finset (Fin r)) (U : Finset (Fin n)) :
    cumulant ν (couple N Z) (subword (tags (r+1) n) (pick D U)) *
      rawMoment ν (couple N Z) (remainder (tags (r+1) n) (pick D U)) =
    joint ν N Z (r-D.card) U.card * moments ν N Z D.card (n-U.card) := by
  rw [tag_cumulant h (picked_true D U) (picked_false D U),
    word_moment ν N Z (left_true D U) (left_false D U)]
  rfl

theorem mixed_root (h : MomentLaw ν (couple N Z)) (r n : ℕ) :
    moments ν N Z (r+1) n =
      ∑ j ∈ range (r+1), (r.choose j:ℝ)*conv (joint ν N Z (r-j)) (moments ν N Z j) n := by
  rw [← binomial_sum,← word_moment ν N Z (mult_true (r+1) n) (mult_false _ _),
    h.expand (tags (r+1) n) (root r n),pick_sum]
  exact sum_congr rfl fun D _ => sum_congr rfl fun U _ => piece h D U

theorem mixed (h : MomentLaw ν (couple N Z))
    (hz : ∀ i k, 3 ≤ k → joint ν N Z i k = 0) :
    Mixed (moments ν N Z) (joint ν N Z) :=
  ⟨hz,mixed_root h⟩

end Subthree.Frob.Loeb.Bias
