import Subthree.MaskedResponseIdentity

/-! The coarse probability enters the fourth-moment estimate and cancels from the average squared length. -/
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

lemma multiplier_bounds (hn : 0 < n) (hr : n ≤ r) (ha : 0 < a) (hf : a ≤ μ.mean f) :
    0 ≤ rowMultiplier μ f n r ∧ rowMultiplier μ f n r * √n ≤ 1/a ∧
    rowMultiplier μ f n r * √n * μ.mean f ≤ 1 := by
  have hf' := ha.trans_le hf
  have hr' := hn.trans_le hr
  unfold rowMultiplier
  have h : √n / r / μ.mean f * √n * μ.mean f ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hf'.ne',div_mul_eq_mul_div,
      Real.mul_self_sqrt hn.le]
    exact (div_le_one hr').mpr hr
  refine ⟨by positivity,?_,h⟩
  rw [le_div_iff₀ ha]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans h

def ConeApprox (ν : Weights V) (T : V → Matrix I I ℝ) (b ε : ℝ) :=
  ∃ P : V → Matrix I I ℝ, (∀ v, (P v).PosSemidef) ∧ (∀ v, (P v).trace ≤ b) ∧
    ν.mean (fun v => ‖T v - P v‖^2) ≤ ε

lemma ConeApprox.zero (ν : Weights V) (I : Type) [Fintype I] (hb : 0 ≤ b) (he : 0 ≤ ε) :
    ConeApprox ν (fun _ => (0 : Matrix I I ℝ)) b ε := by
  exact ⟨fun _ => 0,fun _ => Matrix.PosSemidef.zero,fun _ => by simpa using hb,
    by simpa [Weights.mean_const] using he⟩

end Subthree.Frob.Residual.Retain
