import Subthree.RecoverComponent

/-! A common singular threshold bounds both projection sizes and the remaining operator norm. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

theorem matched_threshold [DecidableEq I] [DecidableEq J] (X : Matrix I J ℝ)
    (ha : 0 < a) :
    ∃ (P : Matrix J J ℝ) (Q : Matrix I I ℝ), IsProj P ∧ IsProj Q ∧ Q*X = X*P ∧
      a^2*‖P‖^2 ≤ ‖X‖^2 ∧ a^2*‖Q‖^2 ≤ ‖X‖^2 ∧ Op (X-X*P) a := by
  obtain ⟨e⟩ := spectrum X zero_le_one
  let t : Spectrum Xᵀ 1 :=
    ⟨e.q,e.p,e.e,e.d,by rw [Matrix.transpose_transpose]; exact e.col,
      by rw [Matrix.transpose_transpose]; exact e.row,e.en,e.dn⟩
  have he : e.E (a^2)*X = X*t.E (a^2) := e.commute (sharp (a^2))
  refine ⟨_,_,t.isProj _,e.isProj _,he,?_,?_,?_⟩
  · rw [Localize.projection_norm (t.isProj _)]
    simpa only [Matrix.frobenius_norm_transpose] using Localize.high_size t (a^2)
  · rw [Localize.projection_norm (e.isProj _)]
    exact Localize.high_size e _
  have ht : Op ((1-e.E (a^2))*X) (√(a^2/1)) := e.E_compl zero_lt_one (sq_pos_of_pos ha)
  rwa [Matrix.sub_mul,Matrix.one_mul,he,div_one,Real.sqrt_sq ha.le] at ht

end Retain

end Residual

end Subthree.Frob
