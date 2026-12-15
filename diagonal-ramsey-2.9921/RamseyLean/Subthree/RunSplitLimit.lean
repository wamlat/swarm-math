import Subthree.RunSplitRead

/-! Convergence of the ordered graph sums for a finite section under the original graph sampling law. -/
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

theorem CountChoice.GraphJumps.split_limit (a : C.GraphJumps J) (j : Bool) (t M : ℝ)
    (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) :
    Converges (Loeb.draws R.rowWeights) (C.orderedSplit j t M h m T z)
      (C.totals J j t M q m ((heads r) ⁻¹' T) z) := by
  filter_upwards [(a.captures q).exact_value,(a.captures r).exact_value,
    (d.matches E Z J.meas).colour,J.score_limit C j t,
    ae_all_iff.mpr (C.follows_loss J q m)] with x hq hr hc hx hl
  have ht := z.total_limit j (J.model.colour (d.sample E Z x)) t M
    (v := fun i => C.byOrdinal q m i (x.val i)) (f := fun b => C.lossAt q m b x)
    hx hl (J.paths.marked_sub q ((heads r) ⁻¹' T) (d.sample E Z x))
  apply ht.congr'
  filter_upwards [hq,hr,label_spec R.edgeColour x] with i hi hi' he
  rw [J.paths.section_read,sampled,sampled,C.ordered_read,hi,hi',he,hc]

end Subthree.Run
