import Subthree.PairedDetection

/-! The encoded product kernel is positive, has bounded norm and pairs with the original overlap. -/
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

def observation (μ : Weights W) (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :=
  encode μ μ (joint v e)

lemma observation_sum (μ : Weights W) (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :
    observation μ v e =
      ∑ j, analysis μ (productRows (v j) (e j)) * (analysis μ (productRows (v j) (e j)))ᵀ := by
  simp only [analysis_left]
  ext i k
  simp only [observation,joint,encode,Matrix.sum_apply,Matrix.of_apply,product_kernel,mul_sum]

lemma observation_pos (μ : Weights W) (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :
    (observation μ v e).PosSemidef := by
  rw [observation_sum]
  apply Matrix.posSemidef_sum
  intro j _
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (analysis μ (productRows (v j) (e j)))

lemma Detection.test_matrix (h : Detection μ x v e n r D B ε) :
    ε < ⟪analysis μ x * (analysis μ x)ᵀ,observation μ v e⟫ := by
  rw [analysis_left,observation,encode_inner,← Weights.avg_rows]
  exact h.test

lemma Detection.obs_norm (h : Detection μ x v e n r D B ε) : ‖observation μ v e‖ ≤ 2*D := by
  have hd := h.prior.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [observation,← real_inner_self_eq_norm_sq,encode_inner,← Weights.avg_rows]
  have hu (i k : W) : joint v e i k * joint v e i k ≤
      2 * squares v i k ^ 2 + 2 * squares e i k ^ 2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (joint_abs v e i k) 2
    rw [sq_abs] at he
    linarith only [he,sq_nonneg (squares v i k - squares e i k)]
  apply (μ.avg_mono hu).trans
  rw [Weights.avg_add,Weights.avg_scale,Weights.avg_scale]
  linarith only [h.first.overlap,h.last.overlap]


end Localize

end Residual

end Subthree.Frob
