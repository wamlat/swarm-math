import Subthree.RetentionQuadraticDirections

/-! The error of a projected quadratic term is controlled by the lost pivot energy. -/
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
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {x : W → Vec J} {M : Matrix J I ℝ}

omit [DecidableEq W] [DecidableEq J]

omit [DecidableEq I] in
lemma projected_sum (hp : IsProj P) (hm : Op M 1) (y : Vec I) :
    ‖M*y+M*(P*y)‖^2 ≤ 4 * ‖y‖^2 := by
  have ha := (hm y).trans_eq (one_mul _)
  have hb := (hm (P*y)).trans_eq (one_mul _)
  have hc := (hp.bound y).trans_eq (one_mul _)
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add ha (hb.trans hc))) 2).trans_eq
  ring

lemma projected_square_error (hx : Quad.SG μ x m k C) (hm : Op M 1) (hp : IsProj P)
    (v : Vec I) (hv : ‖v‖^2 ≤ b*√(m:ℝ)) :
    μ.mean (fun i => (⟪x i,M*v⟫^2 - ⟪x i,M*(P*v)⟫^2)^2) ≤
      (16*C^2*b/√(m:ℝ)) * ‖(1-P)*v‖^2 := by
  have hc := zero_le_one.trans hx.one
  have ht : 0 < (m:ℝ) := by exact_mod_cast hx.power
  have hb := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hv) (by positivity)
  apply (square_difference hx (M*v) (M*(P*v))).trans
  have h₁ := (projected_sum hp hm v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have h₂ : ‖M*v - M*(P*v)‖^2 ≤ ‖(1-P)*v‖^2 := by
    rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hm _).trans_eq (one_mul _)) _
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C*2)) (sqrt_nonneg (m:ℝ)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C*2))
      (sqrt_nonneg (m:ℝ))) (by positivity) (by positivity))
  exact le_of_eq (by field_simp; ring)

end Subthree.Frob.Residual.Retain
