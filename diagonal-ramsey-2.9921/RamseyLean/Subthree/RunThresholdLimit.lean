import Subthree.LoebDiagonalError

/-! A sequence of deletion thresholds recovers every active jump simultaneously on a fixed prefix. -/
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

def JumpData.jumpAt (J : JumpData d E Z) (j : Bool) (x : Point (Pair R.Row)) (l : ℕ) :=
  J.jumps j (J.pathAt x l)

theorem CountChoice.GraphJumps.threshold (h : C.GraphJumps J) (hs : R.ThreePieces E F Z)
    (q : ℕ) (j : Bool) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ x ∂pairLaw R.rowWeights, ∀ l < J.lengthAt q x,
        Tendsto (fun r => C.lossAt q (k r) j x l) atTop (𝓝 (J.jumpAt j x l)) := by
  obtain ⟨k,m,hk,hm,he⟩ := diagonal_error (ρ := pairLaw R.rowWeights)
    (fun k m => C.recordGap J q k m j) (fun _ _ _ => gap_nn ..) (fun _ => h.gap hs q j)
  refine ⟨k,hk,?_⟩
  filter_upwards [h.tracks q j,he] with x hx hz
  intro l hl
  have hb : Tendsto (fun r => C.lossAt q (k r) j x l -
      C.data.value (m r) j (J.pathAt x l)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => abs_nonneg _) (fun r => gap_at hl (C.lossAt q (k r) j x)
        (fun l => C.data.value (m r) j (J.pathAt x l)))
  simpa only [Function.comp_def,sub_add_cancel,zero_add,JumpData.jumpAt] using
    hb.add ((hx l hl).comp hm)

end Subthree.Run
