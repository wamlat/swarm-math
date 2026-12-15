import Subthree.RunPairMoments

/-! Fourth moments of the scaled inner products bound the pair norm of the combined blocks. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)
variable {ρ σ : Weights W} {B : W → V → ℝ}
open Pivot (column column_analysis)

lemma packed_inner (b d : Vec J) (S T : Vec (I × I)) :
    ⟪packCoeff b S,packCoeff d T⟫ = ⟪b,d⟫ + ⟪S,T⟫/2 := by
  rw [packCoeff,packCoeff,pair_inner,pair_inner,inner_zero_left,zero_add,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma packed_square (a b t : ℝ) :
    t^2 * (a+b/2)^2 ≤ 2 * ((t*a)^4 + (t*b)^4) + 2 := by
  have hu (x : ℝ) : x^2 ≤ x^4 + 1/4 := by nlinarith [sq_nonneg (x^2-1/2)]
  linarith only [hu (t*a),hu (t*b),sq_nonneg (t*a - t*b/2),sq_nonneg (t*b)]

theorem packed_pair {x : V → Vec J} {y : V → Vec (I × I)}
    (hx : pairMoment ν n x 1 ≤ b) (hy : pairMoment ν n y 1 ≤ b) :
    n * pairingNorm ν (fun v => packCoeff (x v) (y v)) ≤ √(2*(b+b)+2) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,pairing_sq,← Weights.mean_scale]
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0:ℝ) ≤ 2)) 2)
  have he := ν.mean_mono fun v => ν.mean_mono fun w =>
    packed_square ⟪x v,x w⟫ ⟪y v,y w⟫ n
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_const] at he
  simp only [packed_inner,Weights.mean_scale]
  exact he

end Subthree.Frob.Residual.Retain
