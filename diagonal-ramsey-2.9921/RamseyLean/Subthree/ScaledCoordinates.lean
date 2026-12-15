import Subthree.SingletonCode

/-! Rescaling the large directions spends one factor of the scale in energy and saves it in squared operator norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

lemma scaled_energy {F : Matrix K I ℝ} (hl : 0 ≤ L₀) (μ : Weights W) (x : W → Vec I) :
    energy μ (fun i => (√L₀ • F)*x i) = L₀*energy μ (fun i => F*x i) := by
  simp only [energy,Matrix.smul_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hl,Weights.mean_scale]

lemma scaled_decoder {F : Matrix K I ℝ} (hf : Op F 1) (L₀ : ℝ) :
    Op ((-(√L₀)⁻¹) • Fᵀ) (√L₀)⁻¹ := by
  apply Op.weaken (Op.smul (Op.transpose hf zero_le_one) (-(√L₀)⁻¹))
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (√L₀)⁻¹),mul_one]

lemma scaled_decode {F : Matrix K I ℝ} (he : Fᵀ*F = P) (hl : 0 < L₀) (v : Vec I) :
    ((-(√L₀)⁻¹) • Fᵀ)*((√L₀ • F)*v) = -(P*v) := by
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,
    inv_mul_cancel₀ (by positivity),neg_one_smul,← Matrix.mul_assoc,he]

lemma scaled_size (ha : 0 ≤ a) (hn : 0 ≤ N) (hl : 1 ≤ L₀) :
    a*(N/L₀)^2 ≤ a*N^2*L₀^6 := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hh := div_le_self hn hl
  have hp := zero_le_one.trans hl
  gcongr

end Slots

end Subthree.Frob
