import Subthree.RetentionCellTop

/-! Conditional row covariance error and the pair norm of the column coefficients control the matrix test. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

def pairingNorm (ν : Weights V) (y : V → Vec I) :=
  ‖encode ν ν (Tensor.kernel y)‖

lemma pairing_sq (ν : Weights V) (y : V → Vec I) :
    pairingNorm ν y ^ 2 = ν.mean (fun v => ν.mean fun w => ⟪y v,y w⟫^2) :=
  encode_norm ν ν (Tensor.kernel y)

lemma encode_pair (μ : Weights W) (ν : Weights V) (x : W → Vec I) (y : V → Vec I) :
    encode μ ν (fun w v => ⟪x w,y v⟫) = analysis μ x * (analysis ν y)ᵀ := by
  classical
  simpa only [Matrix.one_mul,Matrix.mul_one] using analysis_inner μ ν x y (1 : Matrix I I ℝ)

lemma pair_top (μ : Weights W) (ν : Weights V) (x : W → Vec I) (y : V → Vec I)
    {N : Matrix I I ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (ho : Op N b) :
    Top (encode μ ν (fun w v => ⟪x w,y v⟫)) (n^2)
      ((‖Quad.cov μ x (fun _ => 1)-N‖+n*b)*pairingNorm ν y) := by
  rw [encode_pair,pairingNorm,← analysis_left,← analysis_right]
  have h : Top (analysis μ x * (analysis ν y)ᵀ) (n^2)
      ((‖(analysis μ x)ᵀ * analysis μ x - N‖+n*b)*‖((analysis ν y)ᵀ)ᵀ * (analysis ν y)ᵀ‖) :=
    Top.product _ _ hn hb ho
  rw [Matrix.transpose_transpose] at h
  exact @h

theorem Split.inner_top (P : Split μ A) (ν : Weights V)
    (x : A → W → Vec I) (y : A → V → Vec I) {N : A → Matrix I I ℝ}
    (hn : 0 ≤ n) (hb : 0 ≤ b) (ho : ∀ a, Op (N a) b) :
    Top (encode μ ν (fun w v => ⟪x (P.tag w) w,y (P.tag w) v⟫)) (n^2)
      (P.law.mean fun a =>
        (‖Quad.cov (P.part a) (x a) (fun _ => 1)-N a‖+n*b)*pairingNorm ν (y a)) := by
  exact P.top (f := fun a w v => ⟪x a w,y a v⟫) (fun a => pair_top _ _ _ _ hn hb (ho a))

end Subthree.Frob.Residual.Retain
