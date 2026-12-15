import Subthree.StableCuts

/-! Bessel's inequality for any linear image of the selected regression coefficients. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

lemma proj_right (hp : IsProj P) (X : Matrix K I ℝ) : ‖X*P‖ ≤ ‖X‖ := by
  simpa only [one_mul] using Op.right hp.bound zero_le_one X

lemma proj_left (hp : IsProj P) (X : Matrix I K ℝ) : ‖P*X‖ ≤ ‖X‖ := by
  simpa only [one_mul] using hp.bound X

lemma Restricted.bessel (h : Restricted μ n z x y A)
    (hi : Isotropic (analysis μ z) n R₀) (hn : 0 < n) (T₀ : Matrix L (I × J) ℝ) :
    ‖T₀*A‖^2 ≤ n*μ.mean (fun i => ‖T₀*prodVec (x i) (y i)‖^2) := by
  obtain ⟨E,he,rfl⟩ := h
  rw [← Matrix.mul_assoc]
  apply (pow_le_pow_left₀ (norm_nonneg _) (proj_right he _) 2).trans
  rw [regressor_eq,Matrix.mul_smul,← Matrix.mul_assoc,norm_smul,Real.norm_eq_abs]
  have hb := Op.right (hi.op hn) (by positivity) (T₀*(analysis μ (productRows x y))ᵀ)
  rw [mul_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (sq_nonneg n)).trans_eq
  rw [mul_pow,Real.sq_sqrt (by positivity),← Matrix.frobenius_norm_transpose (T₀*_),
    Matrix.transpose_mul,Matrix.transpose_transpose,← analysis_map,analysis_norm]
  unfold productRows
  field_simp

lemma variance_energy (hx : Variance μ x (D/n)) (hn : 0 < n) (hD : 0 ≤ D)
    (T₀ : Matrix L I ℝ) : n*μ.mean (fun i => ‖T₀*x i‖^2) ≤ D*‖T₀‖^2 := by
  have he := hx.analysis_op (by positivity) T₀ᵀ
  rw [← analysis_norm,analysis_map]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hn.le).trans_eq
  rw [mul_pow,Real.sq_sqrt (by positivity),Matrix.frobenius_norm_transpose]
  field_simp


end Middle

end Localize

end Residual

end Subthree.Frob
