import Subthree.BandBudget

/-! Both nuclear norm bounds use the same envelope. The orientation of the two moment factors is reversed. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

variable {D}
namespace Budget
variable (h : Budget u η c d b a C d' b' a' C' B)
include h

lemma traces (hf : D.Cut n t F) (hx : Prior μ x n d b a C) (hv : Prior ν v n d' b' a' C') :
    nuclear (encode μ ν (fun i j => D.p₂ n F i (v j))) ≤ B*n ∧
    nuclear (encode μ ν (fun i j => D.energy n F i (v j))) ≤ B*n := by
  have hb := hx.cost
  have hn := hx.power
  have hN : ‖encode μ μ D.N‖ ≤ productSize a C := D.N_bound hx
  constructor
  · apply (D.second_nuclear hf hx ν v).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.secondTrace hn.le)
    conv_rhs => rw [mul_comm _ n,← mul_assoc n,← mul_assoc n,mul_comm n b]
    have hu := (norm_nonneg _).trans hN
    gcongr <;> first | exact higher_prior hv _ | exact higher_prior hx _
  · apply (D.energy_nuclear hf hx ν v).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.energyTrace hn.le)
    conv_rhs => rw [mul_comm _ n,← mul_assoc n,← mul_assoc n,mul_comm n b]
    have hu := (norm_nonneg _).trans hN
    gcongr <;> first | exact higher_prior hv _ | exact higher_prior hx _

end Budget

end Band

end Residual

end Subthree.Frob
