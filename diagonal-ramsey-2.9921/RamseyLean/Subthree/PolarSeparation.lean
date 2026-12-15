import Subthree.SeparatePositive

/-! A common projection separates two rectangular matrices up to one pairing against a contraction on the opposite side. -/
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

variable {H G P : Matrix J J ℝ} {F : Matrix I J ℝ}

lemma modulus (X : Matrix I J ℝ) :
    ∃ U : Matrix I J ℝ, Op U 1 ∧ (Uᵀ*X).PosSemidef ∧
      ∀ P : Matrix J J ℝ, ‖X*P‖ ≤ ‖Uᵀ*X*P‖ := by
  obtain ⟨U,H,hu,he,hh⟩ := polar X
  refine ⟨U,hu,?_,?_⟩
  · rw [hh]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose H
  intro P
  have ht := hu (Uᵀ*X*P)
  rwa [← Matrix.mul_assoc,he,one_mul] at ht

lemma cut_error [DecidableEq J] (hp : IsProj P) (X F : Matrix I J ℝ) :
    ‖X-(X+F)*P‖^2 = ‖X*(1-P)‖^2 + ‖F*P‖^2 := by
  have he : X-(X+F)*P = X*(1-P)-F*P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul]
    abel
  have ho : ⟪X*(1-P),F*P⟫ = 0 := by
    rw [move_right,hp.compl.symm,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,
      hp.square,sub_self,Matrix.mul_zero,inner_zero_right]
  rw [he,norm_sub_sq_real,ho,mul_zero,sub_zero]

theorem separate (X F : Matrix I J ℝ) :
    ∃ P : Matrix J J ℝ, ∃ L : Matrix I I ℝ, IsProj P ∧ Op L 1 ∧
      ‖X-(X+F)*P‖^2 ≤ ⟪L*X,F⟫ := by
  classical
  obtain ⟨U,hu,hh,he⟩ := modulus X
  obtain ⟨V,hv,hg,hf⟩ := modulus F
  obtain ⟨P,hp,ht⟩ := separate_positive hh hg
  refine ⟨P,V*Uᵀ,hp,Op.compose_one hv (Op.transpose hu zero_le_one),?_⟩
  rw [cut_error hp,Matrix.mul_assoc V,move_left]
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (he _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)).trans ht

end Retain

end Residual

end Subthree.Frob
