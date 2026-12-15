import Subthree.TrimOutput

/-! Use a common cut for the two equal slots and a separate cut for the third slot. -/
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

structure Prepared (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (n D ξ K₁ : ℝ) : Prop where
  first : Bounds μ x n D
  last : Bounds μ y n D
  signal : ξ < mixedThird μ x y
  level : 0 < K₁
  primary : Op (form μ n x x y) K₁
  secondary : Op (form μ n y x x) K₁

theorem simultaneous_cuts (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hp : IsProj P) (hq : IsProj Q)
    (hl : (1-P).trace ≤ tolerance D ξ ^ 2 * n^2 / 2)
    (hk : (1-Q).trace ≤ tolerance D ξ ^ 2 * n^2 / 2) :
    ∃ (F : Matrix I I ℝ) (G : Matrix J J ℝ), IsProj F ∧ P*F = F ∧ IsProj G ∧ Q*G = G ∧
      Prepared μ (projectRows F x) (projectRows G y) n D (ξ/2) (cutLevel D (tolerance D ξ)) := by
  have hd := hx.pos
  have he := tolerance_pos hd hξ
  have hK := cut_level_pos hd he
  have ht := mul_le_mul_of_nonneg_left (hx.mixed_bound hy) (sq_nonneg n)
  obtain ⟨F,hf,hF,h₁,hf'⟩ := trim_output hp ((form_first μ n x y).le.trans ht) hd he hl
  obtain ⟨G,hg,hG,h₂,hg'⟩ := trim_output hq ((form_last μ n x y).le.trans ht) hd he hk
  refine ⟨F,G,hf,hF,hg,hG,hx.image hf.bound,hy.image hg.bound,
    retain_third hx hy hξ hs hf hg hf' hg',hK,?_,?_⟩
  · rw [← form_left] at h₁
    exact form_contraction h₁ hK.le hf.bound hg.bound
  rw [← form_left] at h₂
  exact form_contraction h₂ hK.le hf.bound hf.bound

end Localize

end Residual

end Subthree.Frob
