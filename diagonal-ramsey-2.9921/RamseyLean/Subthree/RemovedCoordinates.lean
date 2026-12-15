import Subthree.ThinProjection

/-! Control the discarded Gram kernel at the reciprocal scale by a dimension-free energy bound. -/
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

open Padded (slot)
variable {k l : ℕ}

variable [DecidableEq I] [DecidableEq W] (s₁ : Spectrum (analysis μ x)ᵀ 1)

def thinRows (b : ℝ) := projectRows (restrictAxes s₁.p s₁.d b) x

def leftover (b : ℝ) := projectRows (1 - s₁.E b) x

lemma thin_split (b : ℝ) (i j : W) :
    kernel x i j = kernel (thinRows s₁ b) i j + kernel (leftover s₁ b) i j := by
  rw [kernel_split (s₁.isProj b) x i j,kernel_proj (s₁.isProj b),thinRows,restrictAxes_kernel]
  rfl

lemma leftover_energy (b : ℝ) (hx : ∀ i, ‖x i‖ ≤ D) :
    ‖analysis μ (leftover s₁ b)‖^2 ≤ D^2 := by
  rw [analysis_norm]
  apply μ.mean_le
  intro i
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (((s₁.isProj b).compl.bound (x i)).trans_eq (one_mul _)).trans (hx i)

lemma leftover_moment (hd : 0 < b) (hx : ∀ i, ‖x i‖ ≤ D) :
    gramMoment μ (leftover s₁ b) 2 ≤ b*D^2 := by
  have ho : Op (analysis μ (leftover s₁ b))ᵀ (√b) := by
    unfold leftover projectRows
    rw [analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose]
    intro L _ T
    simpa only [div_one] using s₁.E_compl zero_lt_one hd T
  have he := Op.transpose ho (Real.sqrt_nonneg _) (analysis μ (leftover s₁ b))ᵀ
  rw [Matrix.transpose_transpose,Matrix.frobenius_norm_transpose] at he
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,Real.sq_sqrt hd.le,analysis_left,← real_inner_self_eq_norm_sq,
    encode_inner,← Weights.avg_rows] at hh
  simpa only [gramMoment,sq] using hh.trans
    (mul_le_mul_of_nonneg_left (leftover_energy s₁ b hx) hd.le)


end Localize

end Residual

end Subthree.Frob
