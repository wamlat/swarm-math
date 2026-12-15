import Subthree.RetentionCellPair

/-! The high order matrix estimate. The covariance term is averaged over cells and the projection term loses only one power of the scale. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma cell_scale {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (he : t ≤ δ*n^k) :
    (t + n*b) * (C/n^k) ≤ C * (δ + b/n) := by
  have hp := zero_lt_one.trans_le hn
  have ht : n^2 ≤ n^k := pow_le_pow_right₀ hn hk
  have hu : n*b ≤ b/n * n^k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ht hb]
  apply (mul_le_mul_of_nonneg_right (add_le_add he hu) (by positivity : 0 ≤ C/n^k)).trans_eq
  rw [← add_mul,mul_assoc,mul_div_cancel₀ _ (pow_pos hp k).ne',mul_comm]

theorem Split.high_order (P : Split μ A) (ν : Weights V)
    (x : A → W → Vec I) (y : A → V → Vec I) {N : A → Matrix I I ℝ}
    {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ C) (ho : ∀ a, Op (N a) b)
    (hx : P.law.mean (fun a => ‖Quad.cov (P.part a) (x a) (fun _ => 1)-N a‖) ≤ δ*n^k)
    (hy : ∀ a, pairingNorm ν (y a) ≤ C/n^k) :
    Top (encode μ ν (fun w v => ⟪x (P.tag w) w,y (P.tag w) v⟫)) (n^2)
      (C * (δ + b/n)) := by
  have hp := zero_le_one.trans hn
  apply Top.mono (P.inner_top ν x y hp hb ho) le_rfl
  apply le_trans (b := P.law.mean fun a =>
    (‖Quad.cov (P.part a) (x a) (fun _ => 1)-N a‖+n*b)*(C/n^k))
  · exact P.law.mean_mono fun a => mul_le_mul_of_nonneg_left (hy a) (by positivity)
  rw [Weights.mean_right,Weights.mean_add,Weights.mean_const]
  exact cell_scale hk hn hb hc hx

end Subthree.Frob.Residual.Retain
