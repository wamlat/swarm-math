import Subthree.HighCubic

/-! A single compactness scale suffices for all tests of the prescribed size. -/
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

variable [DecidableEq I] [DecidableEq W] {F : Matrix J W ℝ} {ρ : ℝ}
open Band

lemma cubic_small (hn : 0 < n) (hb : 0 < b) (hd : 0 < δ) (hr : 0 ≤ ρ)
    (he : 0 < ε) (ht : RankTest μ x n (d/b) δ ρ)
    (hop : Op F (√(b/n))) (hf : ‖F‖^2 ≤ d*n) (hm : gramMoment μ x 4 ≤ M)
    (hl : d*b*ρ ≤ (ε/2)^4) (hu : b*M/δ/n < (ε/2)^2) :
    ‖F * Quad.features μ x x‖ < ε := by
  let Y := Quad.features μ x x
  let L := low μ x δ
  have ha : ‖F * (Y * Lᵀ)‖ ≤ ε/2 := by
    by_contra! hc
    exact (pow_lt_pow_left₀ hc (by positivity) (by decide : (4:ℕ) ≠ 0)).not_ge
      ((low_cubic hn hb ht hop hf hr).trans hl)
  have hg : ‖F * (Y * (1-L)ᵀ)‖ < ε/2 := by
    by_contra! hc
    exact ((high_cubic hn hb hd hop hm).trans_lt hu).not_ge
      (pow_le_pow_left₀ (by positivity) hc 2)
  have hh : F*Y = F*(Y*Lᵀ)+F*(Y*(1-L)ᵀ) := by
    rw [← Matrix.mul_add,← Matrix.mul_add,← Matrix.transpose_add,add_sub_cancel,
      Matrix.transpose_one,Matrix.mul_one]
  change ‖F*Y‖ < ε
  rw [hh]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ha hg).trans_eq (add_halves _))

end Retain

end Residual

end Subthree.Frob
