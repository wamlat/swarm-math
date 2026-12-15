import Subthree.RunPredictionCenter

/-! All three limits in each ordered deletion test now follow from the graph decomposition and its sampled jumps. -/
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
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set d.X}

theorem CountChoice.GraphJumps.tests (g : C.GraphJumps J)
    (hs : R.ThreePieces E F Z) : J.Tests := by
  intro j t k q n A ha B hb
  have hB := (tupleCodes k).meas hb
  have ht : (t.val : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast t.property.1,by exact_mod_cast t.property.2.le⟩
  have hm : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨hh,hi⟩ := g.graph_approximation hs j ht hm q ha (J.selection_meas q hB)
  have hz := J.prediction_center hs (J.removes g.independent) j t ha hB
    (q := q) (M := n+1) (hi .linear)
  exact ⟨_,_,J.prediction_hit (j := j) (t := t.val) (q := q) (n := n) ha hB (hi .hit),
    J.prediction_mass (j := j) (t := t.val) (q := q) (M := n+1) ha hB (hi .mass),
    hh.deleted hz⟩

end Subthree.Run
