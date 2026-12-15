import Subthree.RunFactorAction

/-! The restricted and constant factors realize the overlap and zero, respectively. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}

variable (R) (j : Bool)

lemma restricted_matches : (R.restrictedFactor j).Matches (R.overlapScore j) := by
  simp [Factor.Matches,restrictedFactor]

lemma constant_matches : (R.constantFactor j).Matches (fun _ _ _ => 0) := by
  have he (i : ℕ) : R.squareCode i (fun _ _ => 0) = 0 := by
    ext
    simp [squareCode,encode]
  simp [Factor.Matches,constantFactor,he]

lemma constant_entropy (i : ℕ) (v : R.Row i) :
    rowCost (R.columnWeights j i) ((R.constantFactor j).g i v) = 0 := by
  simp [rowCost,constantFactor,Ent.xlog,Weights.mean_const]

theorem restricted_action :
    Tendsto (fun i => (R.rowWeights i).mean fun v => (R.rowWeights i).mean fun w =>
      (Ent.action (R.columnWeights j i) ((R.x i).entries j) (R.restricted j i v) w -
        (R.x i).X j w v)^2) U (𝓝 0) :=
  by
    have ht := Factor.response_square (R.restricted_matches j)
    simpa only [Factor.response,restrictedFactor,overlapScore] using ht

end Subthree.Run
