import Subthree.LocalBounds

/-! The uniform constants depend only on the original graph priors and the fixed spectral endpoints. -/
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

structure Prices (d b a C B M D : ℝ) : Prop where
  unit : 1 ≤ D
  firstVar : b ≤ D
  secondVar : B ≤ D
  firstLength : d ≤ D
  secondLength : M ≤ D
  firstMoment : Weighted.momentBound a C 4 ≤ D^2
  secondMoment : Weighted.momentBound a C 8 ≤ D^2

lemma prices (d b a C B M : ℝ) : ∃ D, Prices d b a C B M D := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop b,eventually_ge_atTop B,
    eventually_ge_atTop d,eventually_ge_atTop M,eventually_ge_atTop (Weighted.momentBound a C 4),
    eventually_ge_atTop (Weighted.momentBound a C 8)] with D hd hf hs hl hm hc he
  have hu : D ≤ D^2 := le_self_pow₀ hd (by decide)
  exact ⟨hd,hf,hs,hl,hm,hc.trans hu,he.trans hu⟩

lemma bounds_of_input (h : ThirdInput μ x y n d b a C q B M ξ)
    (hc : Prices d b a C B M D) : Bounds μ x n D ∧ Bounds μ y n D := by
  have hn := h.prior.power
  refine ⟨⟨hn,hc.unit,h.prior.variance.mono (div_le_div_of_nonneg_right hc.firstVar hn.le),
    (μ.mean_le h.prior.size).trans (mul_le_mul_of_nonneg_right hc.firstLength hn.le),
    (higher_prior h.prior 4).trans hc.firstMoment⟩,hn,hc.unit,
    h.variance.mono (div_le_div_of_nonneg_right hc.secondVar hn.le),
    h.energy.trans (mul_le_mul_of_nonneg_right hc.secondLength hn.le),
    (h.moments 4).trans hc.secondMoment⟩

end Localize

end Residual

end Subthree.Frob
