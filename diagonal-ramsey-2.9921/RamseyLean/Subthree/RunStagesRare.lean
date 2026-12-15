import Subthree.LoebRareChange

/-! Exact realization of the finite stages suffices when their disagreement events have vanishing probability and their totals share one square bound. -/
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

theorem Achieves.of_rare {H : Event (Pair R.Row)} {X : R.AllReadings}
    {Y : Reading → ℝ} {V : ℕ → R.AllReadings} {U₀ : ∀ i, Pair R.Row i → ℝ}
    {D : ℕ → Event (Pair R.Row)}
    (hh : ∀ z, Tendsto (fun i => R.averageOn H X i z) U (𝓝 (Y z)))
    (hs : ∀ a, R.Represents G j t M H (V a))
    (hb : Square (Loeb.draws R.rowWeights) U₀)
    (hx : ∀ᶠ i in U, ∀ w z, |X z i w| ≤ U₀ i w)
    (hv : ∀ a, ∀ᶠ i in U, ∀ w z, |V a z i w| ≤ U₀ i w)
    (hd : Tendsto (fun a => prob (Loeb.draws R.rowWeights) (D a)) atTop (𝓝 0))
    (he : ∀ a, ∀ᶠ i in U, ∀ w, w ∉ D a i → ∀ z, V a z i w = X z i w) :
    R.Achieves G j t M Y := by
  apply Achieves.of_stages hh hs
  intro ε ht
  filter_upwards [(hb.plus hb).rare hd ht] with a ha
  filter_upwards [ha,hx,hv a,he a] with i hi hu hv' he' z
  apply le_trans _ hi
  exact masked_change H (D a) (fun w => hv' w z) (fun w => hu w z) (fun w hw => he' w hw z)

end Subthree.Run
