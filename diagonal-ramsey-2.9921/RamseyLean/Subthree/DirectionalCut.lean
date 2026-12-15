import Subthree.EnvelopeProduct

/-! The low covariance eigenspaces give the required directional bound under any finite law. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

lemma analysis_action (μ : Weights W) (x : W → Vec I) (z : Vec I) :
    ‖analysis μ x*z‖^2 = μ.mean (fun i => ⟪x i,z⟫^2) := by
  rw [squares,Weights.mean]
  apply sum_congr rfl
  intro i _
  simp only [analysis,Frob.rows,Matrix.of_apply,Matrix.mul_apply,entries,
    mul_assoc,← mul_sum,mul_pow,Real.sq_sqrt (μ.nonneg i)]

lemma variance_of_op (hb : 0 ≤ b) (ho : Op (analysis μ x)ᵀ (√b)) :
    Variance μ x b := by
  intro z
  have hh := ho.transpose (Real.sqrt_nonneg _) z
  rw [Matrix.transpose_transpose] at hh
  rw [← analysis_action]
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hb])

lemma contracted_energy {P : Matrix J I ℝ} (hp : Op P 1) (μ : Weights W) (x : W → Vec I) :
    energy μ (fun i => P*x i) ≤ energy μ x :=
  μ.mean_mono fun i => pow_le_pow_left₀ (norm_nonneg _) ((hp (x i)).trans_eq (one_mul _)) 2

variable [DecidableEq I] [DecidableEq W] (s : Spectrum (analysis μ x)ᵀ 1)

lemma low_variance (hb : 0 < b) :
    Variance μ (fun i => (1-s.E b)*x i) b := by
  apply variance_of_op hb.le
  rw [analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose]
  intro L _ X
  simpa only [div_one] using s.E_compl zero_lt_one hb X

lemma low_moment (hb : 0 < b) :
    gramMoment μ (fun i => (1-s.E b)*x i) 2 ≤ b*energy μ x :=
  (Localize.gram_variance (low_variance s hb)).trans
    (mul_le_mul_of_nonneg_left (contracted_energy (s.isProj b).compl.bound μ x) hb.le)

end Slots

end Subthree.Frob
