import Subthree.ResponseCongruence

/-! Pass an entire approximation through a fixed congruence and a column-dependent radial contraction. -/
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
variable {J₀ : Matrix I I ℝ} {T : V → Matrix I I ℝ} {g : V → ℝ}

lemma ConeApprox.congr (h : ConeApprox ν T b ε) (hj : Op J₀ a)
    (ha : 0 ≤ a) (hg : ∀ v, g v ∈ Set.Icc (0:ℝ) 1) :
    ConeApprox ν (fun v => g v • (J₀ * T v * J₀ᵀ)) (a^2 * b) ((a^2)^2 * ε) := by
  obtain ⟨Y,hp,ht,he⟩ := h
  refine ⟨fun v => g v • (J₀ * Y v * J₀ᵀ),fun v => congr_positive (hp v) (hg v).1 _,?_,?_⟩
  · intro v
    rw [Matrix.trace_smul,smul_eq_mul]
    have hh := (congr_trace hj (hp v)).trans (mul_le_mul_of_nonneg_left (ht v) (sq_nonneg _))
    have hb := (norm_nonneg _).trans ((Ent.Normal.norm_trace (hp v)).trans (ht v))
    exact (mul_le_mul_of_nonneg_left hh (hg v).1).trans
      (mul_le_of_le_one_left (by positivity) (hg v).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← Weights.mean_scale]
  apply ν.mean_mono
  intro v
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (congr_error hj ha (hg v) _ _) 2

end Subthree.Frob.Residual.Retain
