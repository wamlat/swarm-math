import Subthree.ChaosSecondLimit

/-! Restore the factors of the graph parameter in finite row covariance estimates. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable {d e p q : ℕ} {L S T : Type} [Fintype L] [Fintype S] [Fintype T]
  {f : Vec K → Vec I} {g : Vec K → Vec J} {ds : S → ℕ} {es : T → ℕ}
  {a c : ℝ}

omit [Fintype I] in
lemma rescaled_second (μ : Weights W) (x : W → Vec I) (hn : 0 ≤ n) :
    Quad.cov μ (fun w => √n • x w) (fun _ => 1) =
      n • Quad.cov μ x (fun _ => 1) := by
  ext i j
  simp only [Quad.cov_entry,Matrix.smul_apply,smul_eq_mul,one_mul,← Weights.mean_scale]
  apply congrArg μ.mean
  funext w
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hn]

lemma rescaled_err (μ : Weights W) (x : W → Vec I) (M : Matrix I I ℝ) (hn : 0 ≤ n) :
    ‖Quad.cov μ (fun w => √n • x w) (fun _ => 1) - n • M‖ =
      n * ‖Quad.cov μ x (fun _ => 1) - M‖ := by
  rw [rescaled_second μ x hn,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]

end Subthree.Frob.Residual.Retain
