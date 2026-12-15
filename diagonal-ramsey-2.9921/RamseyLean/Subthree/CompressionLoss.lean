import Subthree.RegressionForm

/-! The trace lost when removing large singular directions is bounded by the squared norm divided by the cutoff. -/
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

lemma trace_difference (hp : IsProj P) (hf : IsProj F) (hs : P*X = X) :
    X.trace - (F*X*F).trace = ⟪P-F,X⟫ := by
  rw [inner_sub_left,inner_trace,inner_trace,hp.symm,hf.symm,hs,
    Matrix.trace_mul_comm _ F,← Matrix.mul_assoc,hf.square]

theorem compress_fit (hp : IsProj P) (hs : P*X = X) (hk : 0 < K₁) :
    ∃ F, IsProj F ∧ P*F = F ∧ Op (F*X*F) K₁ ∧
      K₁*(X.trace-(F*X*F).trace) ≤ ‖X‖^2 := by
  classical
  obtain ⟨F,hf,he,ho,ht⟩ := supported_cut hp hs hk
  refine ⟨F,hf,he,?_,?_⟩
  · intro L _ Y
    rw [Matrix.mul_assoc]
    exact (ho _).trans (mul_le_mul_of_nonneg_left ((hf.bound _).trans_eq (one_mul _)) hk.le)
  have hb : K₁*‖P-F‖ ≤ ‖X‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,projection_norm (difference_proj hp hf he),Matrix.trace_sub]
    rw [Matrix.trace_sub,Matrix.trace_sub,show
      (1 : Matrix I I ℝ).trace - F.trace - ((1 : Matrix I I ℝ).trace - P.trace) =
      P.trace-F.trace by ring] at ht
    exact ht
  rw [trace_difference hp hf hs]
  apply (mul_le_mul_of_nonneg_left (inner_le _ _) hk.le).trans
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)


end Localize

end Residual

end Subthree.Frob
