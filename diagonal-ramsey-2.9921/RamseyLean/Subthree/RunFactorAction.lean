import Subthree.RunGraphAction

/-! A factor with a known projected overlap has that graph action in mean square. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}

def Factor.response (a : R.Factor j) (i : ℕ) (w v : R.Row i) :=
  Ent.action (R.columnWeights j i) ((R.x i).entries j) (a.g i v) w

def Factor.Matches (a : R.Factor j) (S : R.Scores) :=
  Tendsto (fun i => ‖R.squareCode i (R.overlapScore j i) * (a.D i)ᵀ - R.squareCode i (S i)‖)
    U (𝓝 0)

theorem Factor.applies (a : R.Factor j) :
    Tendsto (fun i => ‖R.squareCode i (a.response i) -
      R.squareCode i (R.overlapScore j i) * (a.D i)ᵀ‖) U (𝓝 0) := by
  have ht := a.mixed.action (R.graphBound_pos j) (R.graph_bounds_transpose j)
  apply ht.congr
  intro i
  rw [← Matrix.frobenius_norm_transpose]
  exact congrArg norm (coded_difference (R.rowWeights i) (R.columnWeights j i)
    ((R.x i).entries j) (a.g i) ((R.x i).factor j) (R.graph_centred j i) (a.D i))

theorem Factor.response_limit {a : R.Factor j} (h : a.Matches S) :
    Tendsto (fun i => ‖R.squareCode i (a.response i) - R.squareCode i (S i)‖) U (𝓝 0) := by
  unfold Factor.Matches at h
  have ht := a.applies.add h
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_sub_le_norm_sub_add_norm_sub _ _ _) ht

theorem Factor.response_square {a : R.Factor j} (h : a.Matches S) :
    Tendsto (fun i => (R.rowWeights i).mean fun v => (R.rowWeights i).mean fun w =>
      (a.response i w v - S i w v)^2) U (𝓝 0) := by
  have ht := (Factor.response_limit h).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr
  intro i
  rw [squareCode,squareCode,← encode_sub,encode_norm,Mixed.err,Weights.mean_comm]

end Subthree.Run
