import Subthree.RunLocalCode

/-! Bounded functions of a finite neighbourhood mark are admissible position tests. -/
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
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

theorem mark_position (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t)
    {f : Mark t → ℝ} {C : ℝ} (hc : 0 < C) (hf : ∀ z, |f z| ≤ C) :
    R.PositionTest (lists B q true) (lists B q false) (atMark B h f) := by
  let T := lists B t true
  let S := lists B t false
  refine PositionTest.stable (T := lists B q true) (S := lists B q false)
    rfl rfl (Prefix.binary B q true) (Prefix.binary B q false) hc (fun _ _ _ _ => hf _)
    (atStage B h f) (fun _ _ _ _ _ => hf _) (stage_position B h hc hf)
    (T.failure S) (T.failure_zero S rfl R.pwr_limit) ?_
  intro r
  filter_upwards [(pairLevel_zero.comp R.pwr_limit).eventually (ge_mem_nhds (radius_pos r))]
    with i hi
  intro w hw l hl
  have he : Clustered (T.larger S i) (R.pwr i) r (T.found S i w) := of_not_not hw
  have ht := readGroup_exact (Prefix.binary B t true i) he hi ((active_extend h w l).mpr hl)
  exact congrArg (fun a => f (markOf B t i a)) ht.symm

end Subthree.Run
