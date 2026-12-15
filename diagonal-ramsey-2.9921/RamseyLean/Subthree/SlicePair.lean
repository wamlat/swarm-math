import Subthree.SliceCover

/-! Pair the quadratic majorant with a small positive matrix from a dominated spectrum. -/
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

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {A P U : Matrix W W ℝ}

omit [DecidableEq I] in
lemma pair_cover (hp : P.PosSemidef) (ha : A.PosSemidef)
    (hh : (δ • (1 : Matrix W W ℝ) - A).PosSemidef)
    (hu : (U + a • (1 : Matrix W W ℝ) + b • (P*P) - P).PosSemidef) (hb : 0 ≤ b) :
    ⟪P,A⟫ ≤ (‖A‖^2+‖U‖^2)/2 + a*A.trace + b*(δ*‖P‖^2) := by
  have he := positive_pair hu ha
  rw [inner_sub_left,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_trace (1 : Matrix W W ℝ),Matrix.transpose_one,Matrix.one_mul,
    sub_nonneg] at he
  have hk := trace_second hh hp
  have h₀ : ⟪(1 : Matrix W W ℝ), P*P⟫ = ‖P‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_trace,Matrix.transpose_one,Matrix.one_mul,
      inner_trace,positive_symm hp]
  rw [inner_sub_left,real_inner_smul_left,h₀,real_inner_comm (P*P),sub_nonneg] at hk
  have hd := sq_nonneg ‖U-A‖
  rw [norm_sub_sq_real] at hd
  linarith only [he,hd,mul_le_mul_of_nonneg_left hk hb]

omit [DecidableEq I] [DecidableEq W] in
lemma sqGram_positive : (sqGram μ x).PosSemidef :=
  encode_positive μ (kernel_positive _)

omit [DecidableEq I] in
lemma sqGram_norm : ‖sqGram μ x‖^2 = gramMoment μ x 4 := by
  rw [sqGram,← analysis_left,lift_analysis,gram_norm,lift_moment]
  rfl

omit [DecidableEq I] [DecidableEq W] in
lemma sqGram_compare (h : (Matrix.of (kernel x) - Matrix.of (kernel y)).PosSemidef) :
    (sqGram μ x - sqGram μ y).PosSemidef := by
  rw [sqGram,sqGram,← encode_sub]
  apply encode_positive
  simp only [lift_kernel]
  exact schur_compare (kernel_positive x) (kernel_positive y) h 2

end Band

end Residual

end Subthree.Frob
