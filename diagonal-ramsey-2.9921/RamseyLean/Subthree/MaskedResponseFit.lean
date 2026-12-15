import Subthree.MaskedResponseRows

/-! Regularity costs may depend on the coarse cell. The leading entropy cost remains uniform. -/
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
variable {f : W → ℝ} {d a : ℝ} {m k : ℕ}
open Ent.Normal (Near answer)

omit [Fintype W] in
lemma masked_fourth (hd : 0 ≤ d) (hf : ∀ w, f w = 0 ∨ f w = 1) (u v : W) (y : W → Vec I) :
    ⟪maskedRows d f y u,maskedRows d f y v⟫^4 ≤ d^4 * ⟪y u,y v⟫^4 := by
  have hh : 0 ≤ d^4 * ⟪y u,y v⟫^4 := by positivity
  unfold maskedRows
  rcases hf u with h|h
  · simpa [h] using hh
  rcases hf v with g|g
  · simpa [g] using hh
  rw [h,g,one_smul,one_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,mul_self_sqrt hd,mul_pow]

theorem masked_fit (hy : Quad.SG μ y m k C) (hd : 0 ≤ d) (hf : ∀ w, f w = 0 ∨ f w = 1)
    (ha : d * √(m:ℝ) ≤ a) :
    Quad.Fit μ (maskedRows d f y) m (1 + √(a*C)) (a^4 * (C^2 * 2)^2) := by
  have hc := zero_le_one.trans hy.one
  refine ⟨by exact_mod_cast hy.power,?_,?_⟩
  · intro w
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply Real.le_sqrt_of_sq_le
    rw [masked_length hd hf]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ d * ‖y w‖^2)
      (show f w ≤ 1 by rcases hf w with h|h <;> simp [h])).trans
    apply (mul_le_mul_of_nonneg_left (hy.length w) hd).trans
    rw [mul_comm C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha hc
  have h4 : μ.avg (fun u v => ⟪y u,y v⟫^4) ≤ (C^2*2)^2 := by
    simpa only [Nat.cast_ofNat] using! hy.kernel 2
  apply (mul_le_mul_of_nonneg_left (μ.avg_mono fun u v => masked_fourth hd hf u v y)
    (sq_nonneg (m:ℝ))).trans
  rw [Weights.avg_scale,← mul_assoc,show (m:ℝ)^2*d^4 = (d*√(m:ℝ))^4 by
    rw [mul_pow,show (4:ℕ) = 2*2 from rfl,pow_mul (√(m:ℝ)),sq_sqrt (by positivity),mul_comm]]
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (sq_nonneg _))

end Subthree.Frob.Residual.Retain
