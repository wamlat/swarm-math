import Subthree.PrefixGapLimit

/-! The total error between graph losses and the actual jumps tends to zero even after multiplication by an arbitrary power of the prefix size. -/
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

def CountChoice.jumpGap (C : CountChoice R E) (J : JumpData d E Z) (q r k : ℕ) (j : Bool)
    (x : Point (Pair R.Row)) :=
  Prefix.gap r (J.lengthAt q x) (C.lossAt q k j x) (J.jumpAt j x)

theorem CountChoice.GraphJumps.jump_gap (h : C.GraphJumps J) (hs : R.ThreePieces E F Z)
    (q r : ℕ) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, Integrable (C.jumpGap J q r k j) (pairLaw R.rowWeights) ∧
      (∫ x, C.jumpGap J q r k j x ∂pairLaw R.rowWeights) ≤ ε := by
  obtain ⟨n,hn,ht⟩ := h.threshold hs q j
  filter_upwards [C.changes_small q r j (half_pos he)] with k hk
  apply gap_limit_integral (g := fun m => C.lossAt q (n m) j) (f := C.lossAt q k j) he.le ht r
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with m hm
  have hu := h.captures.gap_budget (C.follows_loss J q k j) (C.follows_loss J q (n m) j)
    (hk (n m) hm)
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu

end Subthree.Run
