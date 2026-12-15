import Subthree.FixedFeatures

/-! Initial finite hypotheses for localizing a positive third moment in the remainder. -/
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

variable {d q B M ξ : ℝ}

def mixedThird (μ : Weights W) (x : W → Vec I) (y : W → Vec J) :=
  μ.avg (fun i j => kernel x i j ^ 2 * kernel y i j)

structure ThirdInput (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (n d b a C q B M ξ : ℝ) : Prop where
  prior : Prior μ x n d b a C
  projection : Projected μ x n q
  variance : Variance μ y (B/n)
  energy : μ.mean (fun i => ‖y i‖^2) ≤ M*n
  moments : ∀ p : ℕ, gramMoment μ y p ≤ Weighted.momentBound a C (2*p)
  signal : ξ < mixedThird μ x y

lemma Band.fixed_input [DecidableEq I] [DecidableEq W] (h : Prior μ x n d b a C)
    (hp : Projected μ x n q) {l : ℝ} (hl : 0 < l) (hr : l < B)
    (hh : ξ < (Band.fixed μ x n l B).mass) :
    ThirdInput μ x (Band.fixed μ x n l B).z n d b a C q B
      (Weighted.momentBound a C 4/l) ξ := by
  obtain ⟨hv,he,hm⟩ := Band.fixed_prior h hl hr
  exact ⟨h,hp,hv,he,hm,hh.trans_eq (Band.fixed μ x n l B).mixed_mass.symm⟩

end Residual

end Subthree.Frob
