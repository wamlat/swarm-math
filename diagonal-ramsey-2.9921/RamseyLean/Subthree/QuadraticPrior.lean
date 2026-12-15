import Subthree.GraphPrior

/-! Exponential control for a positive test with bounded operator norm and trace. -/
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

variable {Q : Matrix I I ℝ} {q B : ℝ}

lemma scaled_square (h : PositiveRoot Q) (hb : 0 < B) (z : Vec I) :
    ‖((√B)⁻¹ • h.S)*z‖^2 = B⁻¹*⟪z,Q*z⟫ := by
  rw [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt hb.le,← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,h.gram]

theorem Projected.quadratic (hx : Projected μ x n q) (hp : Q.PosSemidef) (hb : 0 < B)
    (ho : Op Q B) (ht : Q.trace ≤ B*n) :
    μ.mean (fun i => exp ((q/B)*⟪x i,Q*x i⟫)) ≤ exp 1 := by
  obtain ⟨h⟩ := positive_root hp
  have he : ‖(√B)⁻¹ • h.S‖^2 ≤ n := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt hb.le,← gram_columns,
      h.gram,inv_mul_le_iff₀ hb]
    exact ht
  have ha : Op ((√B)⁻¹ • h.S) 1 := by
    intro L _ M
    have hu := Op.smul (h.op hb.le ho) (√B)⁻¹ M
    rwa [abs_of_pos (by positivity : 0 < (√B)⁻¹),inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne'] at hu
  simpa only [scaled_square h hb,div_eq_mul_inv,mul_assoc] using hx.estimate ha he

lemma Projected.orthogonal (hx : Projected μ x n q) (hp : IsProj Q) (ht : Q.trace ≤ n) :
    μ.mean (fun i => exp (q*‖Q*x i‖^2)) ≤ exp 1 := by
  apply hx.estimate hp.bound
  rwa [← gram_columns,hp.gram]


end Residual

end Subthree.Frob
