import Subthree.FormSums

/-! Rectangular matrix families with bounds on the two Gram sums. -/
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

structure SplitBounds (A : K → Matrix J I ℝ) (n D K₁ : ℝ) : Prop where
  norm : ‖table A‖ ≤ n*D
  pos : 0 < K₁
  left : Op (sumGram A) (K₁^2)
  right : Op (sumGram (fun k => (A k)ᵀ)) (K₁^2)
  centre : Op (table A) K₁

lemma split_bounds (hk : 0 < K₁) (hx : Op (form μ n x y z) K₁)
    (hy : Op (form μ n y x z) K₁) (hz : Op (form μ n z y x) K₁)
    (hm : ‖form μ n z y x‖ ≤ n*D) : SplitBounds (family μ n x y z) n D K₁ := by
  refine ⟨?_,hk,?_,?_,?_⟩
  · rw [family_table,Matrix.frobenius_norm_transpose]
    exact hm
  · rw [family_left]
    exact op_gram hy hk.le
  · rw [family_right]
    exact op_gram hx hk.le
  rw [family_table]
  exact Op.transpose hz hk.le

lemma Prepared.first_family (h : Prepared μ x y n D ξ K₁) :
    SplitBounds (family μ n x y x) n D K₁ := by
  have ho : Op (form μ n x y x) K₁ := flip_op h.level.le h.primary
  apply split_bounds h.level ho h.secondary ho
  have he : ‖form μ n x y x‖^2 = ‖form μ n x x y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_trace',inner_trace',
      flip_gram μ n x y x]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he |>.le.trans h.form_primary

lemma Prepared.last_family (h : Prepared μ x y n D ξ K₁) :
    SplitBounds (family μ n y x x) n D K₁ :=
  split_bounds h.level h.secondary (flip_op h.level.le h.primary) h.primary h.form_primary

end Localize

end Residual

end Subthree.Frob
