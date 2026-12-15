import Subthree.LikelihoodProduct

/-! A weighted average of absolute contractions is small when both coefficient kernels have small pair moments. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (prodVec productRows kron_product)
open scoped Classical
variable {L : Type} [Fintype L] {p q d e r₁ r₂ : ℕ} {a c : ℝ}
  {x : V → Vec I} {z : V → Vec J} {u : V → Vec K} {v : V → Vec L}

theorem Form.test (h : Form x z p q b u)
    (hn : 0 < n) (hc : 0 ≤ C)
    (hx : pairMoment ν n x p ≤ C^2) (hz : pairMoment ν n z q ≤ C^2)
    (w : Vec K) :
    ν.mean (fun i => |⟪w,u i⟫|) ≤ b * ‖w‖ * √(C/n^(p+q)) := by
  obtain ⟨hb,E,_,M,y,hm,he,hu⟩ := h
  have hk : pairingNorm ν y = pairingNorm ν (fun i => coefficient p q (x i) (z i)) := by
    unfold pairingNorm
    have heq : kernel y = kernel (fun i => coefficient p q (x i) (z i)) := by
      funext i j
      simp only [kernel,he,coefficient_inner]
    rw [heq]
  have ht := average_test ν y (Mᵀ * w)
  rw [hk] at ht
  simp only [hu,move_left Mᵀ,Matrix.transpose_transpose] at ht ⊢
  exact ht.trans (mul_le_mul (Op.transpose hm hb _) (Real.sqrt_le_sqrt
    (coefficient_bound hn hc hx hz)) (Real.sqrt_nonneg _) (by positivity))

lemma Form.scaled (h : Form x z p q (b*√(n^(p+q))) u)
    (hn : 0 < n) (hc : 0 ≤ C)
    (hx : pairMoment ν n x p ≤ C^2) (hz : pairMoment ν n z q ≤ C^2)
    (w : Vec K) :
    ν.mean (fun i => |⟪w,u i⟫|) ≤ b * √C * ‖w‖ := by
  apply (h.test hn hc hx hz w).trans_eq
  rw [Real.sqrt_div hc]
  have ht := Real.sqrt_pos.mpr (pow_pos hn (p+q))
  field_simp

end Subthree.Frob.Residual.Retain
