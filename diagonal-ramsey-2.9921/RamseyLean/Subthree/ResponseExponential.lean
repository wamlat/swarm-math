import Subthree.ColumnMoment

/-! Pass an exponential row bound through a map with arbitrary positive squared operator bound. -/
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

lemma image_exponential {M : Matrix J I ℝ} (hb : 0 < b) (ho : Op M (√b))
    (ha : 0 ≤ a) (h : Weighted.ExpRows μ (kernel x) a C) :
    μ.avg (fun i j => exp ((a/b)*|kernel (fun w => M*x w) i j|)) ≤ 2*C := by
  let A := (√b)⁻¹ • M
  have hA : Op A 1 := by
    intro L _ Z
    have he := Op.smul ho (√b)⁻¹ Z
    rwa [abs_of_pos (by positivity : 0 < (√b)⁻¹),inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne'] at he
  have he := exp_compare (kernel_positive x) (kernel_positive _) (kernel_order hA x) ha h
  have hu (i j : W) : kernel (fun w => A*x w) i j =
      b⁻¹ * kernel (fun w => M*x w) i j := by
    simp only [kernel,A,Matrix.smul_mul,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt hb.le]
  simpa only [hu,abs_mul,abs_of_pos (inv_pos.mpr hb),div_eq_mul_inv,mul_assoc] using he

lemma raw_length (h : Weighted.Input μ ν T n r u η c) (i : W) :
    ‖raw ν T r i‖^2 ≤ (2/c)^2*n := by
  rw [← real_inner_self_eq_norm_sq]
  change kernel (raw ν T r) i i ≤ _
  rw [raw_gram ν T (h.power.trans_le h.low).le]
  exact h.control.1.diag i


end Residual

end Subthree.Frob
