import Subthree.BulkReweight

/-! The centered neighborhood map has small energy under every bounded projection of squared norm at most n. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

open Residual.Retain Residual.Localize
variable {A : Matrix W I ℝ} {B : Matrix I V ℝ} {P : Matrix I I ℝ}

lemma bias_top (ht : Signs.Bounds μ ν L n b C) (hn : 0 < n)
    (hd : Ent.Density ρ μ h) (hh : h + exp 1 ≤ a*√n)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ i y, X i y = f i * L i y / n) :
    Top (analysis ν (columns ρ X))ᵀ n (a/Signs.exponent C / √n) := by
  rw [dual]
  suffices H : Top (analysis ρ (fun i => Pivot.scalar ν (X i)))ᵀ n
      (a/Signs.exponent C / √n) by
    have ht' : Top _ _ _ := H.transpose
    rw [Matrix.transpose_transpose] at ht'
    exact @ht'
  intro J _ M ho hm
  have he (x : W → Vec V) : ‖M*(analysis ρ x)ᵀ‖^2 = ρ.mean (fun w => ‖M*x w‖^2) := by
    rw [← analysis_norm,analysis_map,← Matrix.frobenius_norm_transpose (analysis ρ x * _),
      Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [he]
  have h₁ (i : W) : ‖M*Pivot.scalar ν (X i)‖^2 ≤ ‖M*raw ν L n i‖^2 / n := by
    rw [funext (hx i),scaled hn,Matrix.mul_smul,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,div_pow,Real.sq_sqrt hn.le,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (hf i).1 (hf i).2)) hn.le
  apply (ρ.mean_mono h₁).trans
  simp only [div_eq_mul_inv,Weights.mean_right]
  apply (mul_le_mul_of_nonneg_right (reweighted ht hn hd hh ho hm) (inv_nonneg.mpr hn.le)).trans_eq
  rw [mul_assoc,show √n * n⁻¹ = (√n)⁻¹ by
    rw [← div_eq_mul_inv,div_eq_iff hn.ne',← mul_left_inj' (by positivity : √n ≠ 0),
      mul_comm (√n)⁻¹ n,mul_assoc,inv_mul_cancel₀ (by positivity : √n ≠ 0),mul_one,
      Real.mul_self_sqrt hn.le],
    div_eq_mul_inv]


end Bulk

end Subthree
