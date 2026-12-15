import Subthree.BandMass

/-! Scale the scores by the square root of their spectral weights and compute their mean cost. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)

def g (n : ℝ) (l : I × I) := n * D.value l

def e (n : ℝ) (w : W) : Vec (I × I) :=
  Tensor.vec fun l => √(D.g n l) * D.z w l ()

lemma g_nonneg (hn : 0 ≤ n) (l : I × I) : 0 ≤ D.g n l := mul_nonneg hn (D.value_nn _)

lemma g_sum (n : ℝ) : (∑ l, D.g n l ^ 2) = n^2 * D.mass := by
  simp only [g,mass,mul_pow,mul_sum]

lemma score_sq (l : I × I) : μ.mean (fun w => D.z w l () ^ 2) = D.value l := by
  simp only [sq,D.score,ite_true]

lemma e_mean (hn : 0 ≤ n) : μ.mean (fun i => ‖D.e n i‖^2) = n * D.mass := by
  simp only [squares,e,Tensor.vec,Matrix.of_apply,Labels.mean_fin,mul_pow,
    Real.sq_sqrt (D.g_nonneg hn _),Weights.mean_scale,D.score_sq]
  simp only [mass,g,mul_sum,sq,mul_assoc]

lemma z_energy (h : ∀ l, D.value l = 0 ∨ a ≤ n * D.value l) :
    a * μ.mean (fun i => ‖D.z i‖^2) ≤ n * D.mass := by
  rw [D.mean_square,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  rcases h l with he|hu
  · simp [he]
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (D.value_nn l)

lemma z_variance (hb : 0 ≤ b) (h : ∀ l, D.value l ≤ b) : Variance μ D.z b := by
  intro v
  have he := Quad.cov_form μ D.z (fun _ => 1) v v
  rw [D.covariance] at he
  simp only [one_mul,← sq] at he
  rw [← he,sq,← mul_assoc]
  have hd : Op (Matrix.diagonal D.value) b :=
    Op.diag hb fun j => by rw [abs_of_nonneg (D.value_nn _)]; exact h j
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))


end Band

end Residual

end Subthree.Frob
