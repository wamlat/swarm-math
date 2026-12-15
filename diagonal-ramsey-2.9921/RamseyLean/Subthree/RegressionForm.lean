import Subthree.WhiteSignal

/-! Relate the trace and size of the regression Gram matrix to the weighted test. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

def fit (n : ℝ) (Z : Matrix W I ℝ) (N : Matrix W W ℝ) :=
  n^2 • (Zᵀ*N*Z)

lemma fit_trace (n : ℝ) (Z : Matrix W I ℝ) (N : Matrix W W ℝ) :
    (fit n Z N).trace = n^2 * ⟪Z*Zᵀ,N⟫ := by
  rw [fit,Matrix.trace_smul,smul_eq_mul,inner_trace,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.trace_mul_comm _ Z,Matrix.mul_assoc]

lemma Isotropic.fit_support (h : Isotropic Z n P) (N : Matrix W W ℝ) :
    P * fit n Z N = fit n Z N := by
  have he := congrArg Matrix.transpose h.range
  rw [Matrix.transpose_mul,h.proj.symm] at he
  rw [fit,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,he]

lemma Isotropic.fit_size (h : Isotropic Z n P) (hn : 0 < n) (hb : ‖N‖ ≤ 2*D) :
    ‖fit n Z N‖ ≤ 2*D*n := by
  have he := (Op.right (h.op hn) (Real.sqrt_nonneg _) (Zᵀ*N)).trans
    (mul_le_mul_of_nonneg_left (Op.transpose (h.op hn) (Real.sqrt_nonneg _) N)
      (Real.sqrt_nonneg _))
  rw [fit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity)] at he
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (sq_nonneg n)).trans_eq (by field_simp)

lemma fit_project (n : ℝ) (Z : Matrix W I ℝ) (N : Matrix W W ℝ) (hf : IsProj F) :
    fit n (Z*F) N = F * fit n Z N * F := by
  simp only [fit,Matrix.transpose_mul,hf.symm,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

lemma Isotropic.restrict (h : Isotropic Z n P) (hf : IsProj F) (he : P*F = F) :
    Isotropic (Z*F) n F := by
  refine ⟨hf,?_,by rw [Matrix.mul_assoc,hf.square]⟩
  rw [Matrix.transpose_mul,hf.symm,← Matrix.mul_assoc,Matrix.mul_assoc F Zᵀ Z,
    ← Matrix.smul_mul,← Matrix.mul_smul,h.gram,Matrix.mul_assoc,he,hf.square]


end Localize

end Residual

end Subthree.Frob
