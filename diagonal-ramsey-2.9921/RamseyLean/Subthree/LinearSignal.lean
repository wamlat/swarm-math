import Subthree.BandSignal

/-! The exact graph payoff of the uncompressed linear test, followed by the cubic bound for its mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

lemma gain_encode (n : ℝ) (K : W → W → ℝ) :
    encode μ μ (D.gain n K) = n • (encode μ μ (D.product K) * encode μ μ K) := by
  unfold gain
  rw [encode_smul,encode_comp]

lemma q₀_encode (n : ℝ) (ν : Weights V) (T : W → V → ℝ) :
    encode μ ν (D.q₀ n T) =
      n • (encode μ μ D.N * encode μ μ (kernel x) * encode μ ν T) := by
  rw [q₀,encode_comp,D.gain_encode,Matrix.smul_mul]
  rfl

theorem linear_signal (n : ℝ) (hr : 0 < r) (hx : kernel x = Weighted.gram ν T r) :
    μ.mean (fun w => ν.mean fun y => T w y * D.q₀ n T w y) = n * D.signal r := by
  have he : encode μ ν T * (encode μ ν T)ᵀ = r • encode μ μ (kernel x) := by
    rw [hx,encode_gram,smul_inv_smul₀ hr.ne']
  rw [← encode_inner,real_inner_comm,D.q₀_encode,real_inner_smul_left,move_right,he,
    real_inner_smul_right,move_right,positive_symm (encode_positive μ (kernel_positive x))]
  rfl

theorem cubic_payoff (hp : Prior μ x n d b a C) (hd : 0 ≤ d) (hr : n ≤ r)
    (hx : kernel x = Weighted.gram ν T r) :
    n*D.mass^3 ≤ ‖encode μ μ D.N‖^2 * d *
      μ.mean (fun w => ν.mean fun y => T w y * D.q₀ n T w y) := by
  rw [D.linear_signal n (hp.power.trans_le hr) hx,mul_left_comm _ n]
  exact mul_le_mul_of_nonneg_left (D.mass_cube hp hd hr) hp.power.le


end Band

end Residual

end Subthree.Frob
