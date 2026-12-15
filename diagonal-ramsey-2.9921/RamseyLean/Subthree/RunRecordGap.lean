import Subthree.RunRecordLoss

/-! The finite local loss estimate bounds the integral of the error over every recorded prefix. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {C : CountChoice R E} {J : JumpData d E Z}

def CountChoice.recordGap (C : CountChoice R E) (J : JumpData d E Z)
    (q k m : ℕ) (j : Bool) (x : Point (Pair R.Row)) :=
  Prefix.gap 0 (J.lengthAt q x) (C.lossAt q k j x)
    (fun l => C.data.value m j (J.pathAt x l))

theorem CountChoice.GraphJumps.gap (h : C.GraphJumps J) (hs : R.ThreePieces E F Z)
    (q : ℕ) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ m in atTop, Integrable (C.recordGap J q k m j) (pairLaw R.rowWeights) ∧
      (∫ x, C.recordGap J q k m j x ∂pairLaw R.rowWeights) ≤ ε := by
  filter_upwards [hs.local_loss C q j _ (half_pos he)] with k hk
  filter_upwards [hk] with m hm
  have hh := h.captures.gap_budget (d := 0)
    (C.follows_loss J q k j) (h.follows_local q m j)
    (hm.mono fun i hi => (rowGap_le C.lists q _ _ i).trans hi)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh

end Subthree.Run
