import Subthree.IndexProjection

/-! Realize the high covariance projection in a space with dimension equal to its trace. -/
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

variable [DecidableEq I]

def restrictAxes (q : Axes I) (d : I → ℝ) (δ : ℝ) :=
  slot (inclusion d δ)*q.Qᵀ

lemma restrictAxes_op (q : Axes I) (d : I → ℝ) (δ : ℝ) :
    Op (restrictAxes q d δ) 1 :=
  Op.compose_one (Padded.slot_bound _) q.ortho.transpose.isometry

lemma restrictAxes_gram (q : Axes I) (d : I → ℝ) (δ : ℝ) :
    (restrictAxes q d δ)ᵀ * restrictAxes q d δ = q.mat (fun i => sharp δ (d i)) := by
  rw [restrictAxes,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc q.Q,inclusion_gram]
  rfl

omit [Fintype W] in
lemma restrictAxes_kernel (q : Axes I) (d : I → ℝ) (δ : ℝ) (x : W → Vec I)
    (i j : W) :
    kernel (projectRows (restrictAxes q d δ) x) i j =
      ⟪x i,q.mat (fun l => sharp δ (d l)) * x j⟫ := by
  rw [kernel,projectRows,projectRows,move_left,← Matrix.mul_assoc,restrictAxes_gram]

variable [DecidableEq W] (s₁ : Spectrum (analysis μ x)ᵀ 1)

lemma thin_dimension (hd : 0 < δ) (hn : 0 < n) (hx : ∀ i, ‖x i‖ ≤ D)
    (hk : D^2 ≤ δ*k) :
    (Fintype.card (keep s₁.d (δ/n)) : ℝ) ≤ (k:ℝ)*n := by
  rw [thin_card s₁.p]
  apply le_of_mul_le_mul_left _ (div_pos hd hn)
  apply (high_size s₁ (δ/n)).trans
  rw [Matrix.frobenius_norm_transpose,analysis_norm]
  have he : μ.mean (fun i => ‖x i‖^2) ≤ D^2 :=
    μ.mean_le fun i => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
  exact he.trans (hk.trans_eq (by field_simp))


end Localize

end Residual

end Subthree.Frob
