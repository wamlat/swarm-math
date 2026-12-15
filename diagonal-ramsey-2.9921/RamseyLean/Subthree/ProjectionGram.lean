import Subthree.RemainderThird

/-! A discarded projection with small trace has a small Gram kernel in squared mean. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

def projectRows (P : Matrix J I ℝ) (x : W → Vec I) (i : W) := P * x i

lemma projection_norm (hp : IsProj P) : ‖P‖^2 = P.trace := by
  rw [← real_inner_self_eq_norm_sq,inner_trace,hp.symm,hp.square]

lemma gram_variance (hv : Variance μ x b) :
    gramMoment μ x 2 ≤ b*μ.mean (fun i => ‖x i‖^2) := by
  rw [gramMoment,Weights.avg_columns,← Weights.mean_scale]
  exact μ.mean_mono fun i => hv (x i)

lemma projection_moment (hv : Variance μ x b) (hb : 0 ≤ b) (hp : IsProj P) :
    gramMoment μ (projectRows P x) 2 ≤ b^2*P.trace := by
  apply (gram_variance (hv.compose hb hp.bound)).trans
  rw [sq,mul_assoc,← projection_norm hp]
  exact mul_le_mul_of_nonneg_left (hv.measure P) hb

lemma small_loss (hn : 0 < n) (hv : Variance μ x (b/n)) (hb : 0 ≤ b)
    (hp : IsProj P) (ht : P.trace ≤ δ*n^2) :
    gramMoment μ (projectRows P x) 2 ≤ b^2*δ := by
  exact ((projection_moment hv (div_nonneg hb hn.le) hp).trans
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans_eq (by field_simp)

omit [Fintype W] in
lemma kernel_split [DecidableEq I] (hp : IsProj P) (x : W → Vec I) (i j : W) :
    kernel x i j = kernel (projectRows P x) i j + kernel (projectRows (1-P) x) i j := by
  rw [kernel,kernel,kernel,projectRows,projectRows,projectRows,projectRows,
    move_left,move_left (1-P),← Matrix.mul_assoc,← Matrix.mul_assoc (1-P)ᵀ,
    hp.symm,hp.square,hp.compl.symm,hp.compl.square,← inner_add_right,
    ← Matrix.add_mul,show P+(1-P) = 1 by abel,Matrix.one_mul]

end Localize

end Residual

end Subthree.Frob
