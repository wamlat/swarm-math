import Subthree.GraphRows

/-! Identify a Euclidean compression as a weighted projection probe, with the exact scale. -/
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

open Signs

omit [Fintype W] [Fintype I] in
lemma probe_entries (ν : Weights V) (T : W → V → ℝ) (r : ℝ)
    (M : Matrix I V ℝ) (i : W) (l : I) :
    imageRow ν T (functions ν ((√r)⁻¹ • Mᵀ)) i l = (M * raw ν T r i) l () := by
  rw [imageRow,Weights.mean,Matrix.mul_apply]
  apply sum_congr rfl
  intro y _
  change ν.mass y * (T i y * unweight ν (fun j => ((√r)⁻¹ • Mᵀ) j l) y) = _
  rw [mul_left_comm (ν.mass _) (T _ _),unweight_mass]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply,raw,Tensor.vec,Matrix.of_apply]
  ring

theorem projection_rows (h : Bounds μ ν T r b C) (hr : 0 < r)
    {M : Matrix I V ℝ} (ho : Op M 1) (hn : ‖M‖^2 ≤ r) :
    μ.mean (fun i => exp (exponent C * ‖M * raw ν T r i‖^2)) ≤ exp 1 := by
  have hp : Op ((√r)⁻¹ • Mᵀ) ((√r)⁻¹) := by
    intro L _ Z
    simpa only [abs_of_pos (by positivity : 0 < (√r)⁻¹),mul_one] using
      Op.smul (ho.transpose zero_le_one) (√r)⁻¹ Z
  have he : ‖(√r)⁻¹ • Mᵀ‖^2 ≤ 1 := by
    rw [norm_smul,Matrix.frobenius_norm_transpose,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
      Real.sq_sqrt hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact hn
  have ht : r*((√r)⁻¹)^2 ≤ 1 := by
    rw [inv_pow,Real.sq_sqrt hr.le,mul_inv_cancel₀ hr.ne']
  simpa only [lengthSq,probe_entries,squares] using matrix_exponential h hr hp he ht


end Residual

end Subthree.Frob
