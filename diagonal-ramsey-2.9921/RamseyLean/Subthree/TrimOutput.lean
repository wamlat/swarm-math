import Subthree.FormContractions

/-! Bound a single output split by cutting only its output space while respecting prescribed previous losses. -/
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

variable [DecidableEq I] [DecidableEq J]

theorem trim_output (hp : IsProj P) {A : Matrix I J ℝ} (ha : ‖A‖^2 ≤ n^2*D^2)
    (hd : 0 < D) (he : 0 < ε) (hl : (1-P).trace ≤ ε^2*n^2/2) :
    ∃ F : Matrix I I ℝ, IsProj F ∧ P*F = F ∧
      Op (F*A) (cutLevel D ε) ∧ (1-F).trace ≤ ε^2*n^2 := by
  have hh : P*(P*A) = P*A := by rw [← Matrix.mul_assoc,hp.square]
  obtain ⟨F,hf,hs,ho,hu⟩ := supported_cut hp hh (cut_level_pos hd he)
  rw [← Matrix.mul_assoc,reverse_support hp hf hs] at ho
  have hk : ‖P*A‖ ≤ ‖A‖ := (hp.bound A).trans_eq (one_mul _)
  refine ⟨F,hf,hs,ho,trim_cost hd he hl ?_⟩
  rw [mul_comm (D^2)]
  exact hu.trans ((pow_le_pow_left₀ (norm_nonneg _) hk _).trans ha)

end Localize

end Residual

end Subthree.Frob
