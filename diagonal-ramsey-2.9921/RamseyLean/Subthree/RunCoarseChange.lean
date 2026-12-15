import Subthree.CoarseDifference

/-! Displacement of the unnormalized coefficient arrays on nested graph cells. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

open Weighted
variable {K : ℕ → Type} [∀ i, Fintype (K i)]
  {x : ∀ i, R.Row i → Vec (K i)} {D H : Level R.Row}

def coarseError (R : Run P) (j : Bool) {K : ℕ → Type} [∀ i, Fintype (K i)]
    (x : ∀ i, R.Row i → Vec (K i)) {D H : Level R.Row} (h : H.Finer D) (i : ℕ) :=
  (finiteSplit R.rowWeights H i).law.mean fun a =>
    (R.columnWeights j i).mean fun v =>
      ‖signal ((finiteSplit R.rowWeights D i).part (parent h a)) (x i)
          (R.normalized j i) (R.pwr i) v -
        signal ((finiteSplit R.rowWeights H i).part a) (x i)
          (R.normalized j i) (R.pwr i) v‖^2

lemma coarse_le (j : Bool) (x : ∀ i, R.Row i → Vec (K i)) (h : H.Finer D) :
    ∀ᶠ i in U, R.coarseError j x h i ≤
      changeEnergy R.rowWeights (tensorRows x (R.graphVector j)) h i := by
  filter_upwards [R.matrix_input j] with i hi
  apply Weights.mean_mono
  intro a
  exact signal_distance _ _ _ (x i) ((R.x i).entries j) hi.power hi.low

end Subthree.Run
