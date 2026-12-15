import Subthree.RetainLists

/-! For every fixed accuracy, preserve both approximations, the common observation size, and all admissibility bounds. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def AccurateAt (E F : Projector R.Row) (ε : ℝ) (L : Filter ℕ) :=
  ∃ (T : Frob.Partition R.Row R.pwr) (b : ℕ → ℝ), Rates.Slow b ∧
    (∀ᶠ i in L, Observe.size (T.part i) ≤ b (R.pwr i)) ∧
    ∀ j : Bool,
      (∃ K ∈ Submodule.span ℝ (Padded.kernelsAt R.rowWeights R.slotIndex T L),
        ∀ᶠ i in L, (R.rowWeights i).avg (fun w v =>
          (R.kernel (R.part E j) i w v - K i w v)^2) < ε) ∧
      (∃ Q ∈ Submodule.span ℝ (Quad.testsAt R.rowWeights R.quadIndex R.pwr L),
        ∀ᶠ i in L, (R.rowWeights i).avg (fun w v =>
          (R.kernel (R.part F j) i w v - Q i w v)^2) < ε)

variable {R} {E F Z : Projector R.Row}

lemma ThreePieces.keep_approx (h : R.ThreePieces E F Z) {ε : ℝ} (he : 0 < ε) :
    Retain (R.AccurateAt E F ε) := by
  obtain ⟨T,_,ht⟩ := h.predict (blank _ _) he
  obtain ⟨b,hb,hs⟩ := T.size_bound
  choose K hk hv using ht
  choose Q hq hu using fun j => h.approximate j he
  have hr := Retain.all (fun j =>
    ((Padded.keep_prediction (hk j)).and (Retain.event (hv j))).and
      ((Quad.keep_combination (hq j)).and (Retain.event (hu j))))
  exact ((Retain.event hs).and hr).mono fun L hl =>
    ⟨T,b,hb,hl.1,fun j => ⟨⟨K j,(hl.2 j).1⟩,⟨Q j,(hl.2 j).2⟩⟩⟩

end Subthree.Run
