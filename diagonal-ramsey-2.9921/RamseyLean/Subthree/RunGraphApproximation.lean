import Subthree.RunStageBatch

/-! Discharge the graph construction and obtain the three approximation limits for all measurable selections of tuple marks. -/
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
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

theorem CountChoice.batches (C : CountChoice R E) : C.HasBatches :=
  fun h T => ⟨_,C.stages h T,C.stage_batch h T⟩

theorem CountChoice.GraphJumps.graph_approximation (g : C.GraphJumps J)
    (hs : R.ThreePieces E F Z) (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M)
    (q : ℕ) {A : Set d.X} (ha : A ∈ d.C.sets) (hb : MeasurableSet B) :
    R.Achieves (R.regularScore E) j t M (J.report j t M q (project d.levels ⁻¹' A) B) ∧
      ∀ z, Integrable (J.exactTotal j t M q B z) (pairLaw R.rowWeights) :=
  g.approximation hs C.batches j ht hm q ha hb

end Subthree.Run
