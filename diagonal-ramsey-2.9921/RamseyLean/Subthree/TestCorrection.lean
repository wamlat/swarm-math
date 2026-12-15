import Subthree.TestParameters

/-! The loss in replacing both linear forms is uniform in the amplitude after increasing the lower cutoff. -/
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

variable {D}
namespace Estimates
variable (h : D.Estimates n t δ F ν v B)
include h

lemma correction (ha : Parameters n t δ B τ ε γ) (hv : v = response μ x T)
    (hr : τ*nuclear (encode μ ν H - encode μ ν (D.q₀ n T)) ≤ B*n)
    (hl : √t*nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ B*n) :
    nuclear (encode μ ν (D.correction n τ F v H)) ≤ (2*B+2+B)*n := by
  subst v
  have hp := Real.sqrt_pos.2 h.tpos
  have ht := zero_lt_one.trans_le ha.amplitude
  have hf : τ*nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ n := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hl ht.le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right ha.linear h.npos.le))
  apply (D.correction_trace n ht.le F T H ν).trans
  linarith only [hr,hf,h.secondTrace]

def charge (B : ℝ) := 1+1+4*B+4+4*(2*B+2+B)

lemma charge_bound (ha : Parameters n t δ B τ ε γ)
    (hg : D.Tails n τ F ν v H γ tailBudget)
    (hc : nuclear (encode μ ν (D.correction n τ F v H)) ≤ (2*B+2+B)*n) :
    1+D.weightCost n τ ε F v H ν (D.test n τ ε F v H ν) ≤ charge B*ε*n := by
  have hw := h.weighted hg ha.step.le ha.tail (scale_positive τ B) le_rfl ha.displacement
  have he := D.mean_entropy hg ha.step.le ha.tail
  have hs := (h.shear τ).trans (mul_le_mul_of_nonneg_right ha.shear h.npos.le)
  unfold weightCost charge
  linarith only [ha.large,he,hs,mul_le_mul_of_nonneg_left h.points ha.step.le,
    mul_le_mul_of_nonneg_left hw ha.step.le,mul_le_mul_of_nonneg_left hc ha.step.le]

end Estimates

end Band

end Residual

end Subthree.Frob
