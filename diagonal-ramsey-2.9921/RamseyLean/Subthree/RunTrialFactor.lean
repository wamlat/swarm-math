import Subthree.RunFiniteTilt

/-! Choose one diagonal sequence and obtain the full factor, its overlap action and the entropy bound. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}


theorem Trials.realizes (h : R.Trials j S b) : R.Realizes j S b := by
  obtain ⟨C,k,q,hk,hq⟩ := h.choose
  have he := Ultra.allowance_limit.comp hk
  have hp : Powers R.rowWeights (R.columnWeights j) (fun i => (q i).g) := by
    intro p
    refine ⟨C p,?_⟩
    filter_upwards [hq,hk.eventually (eventually_ge_atTop p)] with i hi hm
    rw [abs_of_nonneg (power_nn _ _ _ _)]
    exact hi.powers p hm
  have ht : Invisible R.pwr (fun i => (q i).error j) := by
    apply Invisible.mono he
    filter_upwards [hq] with i hi
    exact hi.mixed
  let A : R.Factor j := {
    g := fun i => (q i).g
    D := fun i => (q i).D
    nn := hq.mono fun _ hi => hi.nn
    powers := hp
    contraction := by
      filter_upwards [hq] with i hi
      exact hi.contraction
    mixed := ht }
  refine ⟨A,?_,Factor.of_entropy ?_⟩
  · change Tendsto (fun i => (q i).distance j S) U (𝓝 0)
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hq.mono fun _ hi => hi.action) he
  change Tendsto (fun i => (q i).excess j b) U (𝓝 0)
  exact squeeze_zero' (.of_forall fun i => (q i).excess_nn j b) (hq.mono fun _ hi => hi.cost) he

lemma trials_tilt {G : Bool → R.Scores}
    (h : R.Trials j (fun i w v => t * G j i w v) b) : R.Tilt G j t b :=
  h.realizes

end Subthree.Run
