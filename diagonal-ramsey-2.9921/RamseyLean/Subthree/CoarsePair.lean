import Subthree.CoarseColumn

/-! Encode the two coefficient vectors in the mixed feature space with a zero constant coordinate. -/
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

def packCoeff (b : Vec J) (S : Vec (I × I)) : Vec (Feature I J) :=
  pairVec 0 (pairVec b ((1/√2) • S))

omit [Fintype I] [Fintype J] in
lemma pack_smul (b : Vec J) (S : Vec (I × I)) (r : ℝ) :
    packCoeff (r • b) (r • S) = r • packCoeff b S := by
  ext (_|(_|_))
  · exact (mul_zero r).symm
  · rfl
  change (1/√2) * (r * _) = r * ((1/√2) * _)
  rw [mul_left_comm]

omit [Fintype I] [Fintype J] in
lemma pack_sub (b b' : Vec J) (S S' : Vec (I × I)) :
    packCoeff b S - packCoeff b' S' = packCoeff (b-b') (S-S') := by
  ext (_|(_|_))
  · exact sub_zero 0
  · rfl
  exact (mul_sub _ _ _).symm

lemma pack_norm (b : Vec J) (S : Vec (I × I)) :
    ‖packCoeff b S‖^2 = ‖b‖^2 + ‖S‖^2/2 := by
  rw [packCoeff,pair_norm,pair_norm,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Subthree.Frob.Residual.Retain
