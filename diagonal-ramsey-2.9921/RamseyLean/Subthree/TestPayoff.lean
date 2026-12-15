import Subthree.TestCorrection

/-! After the entropy comparison the bound on amplitude times signal is independent of amplitude. -/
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

def payoff (u η c B : ℝ) :=
  (Signs.jointCost u η c * charge B + 2*(2/c) + 2*√(Weighted.cost u η c)*B)/2

theorem payoff_bound (hi : Weighted.Input μ ν T n r u η c)
    (hx : kernel x = Weighted.gram ν T r) (hv : v = response μ x T)
    (ha : Parameters n t δ B τ ε γ) (hg : D.Tails n τ F ν v H γ tailBudget)
    (hr : τ*nuclear (encode μ ν H - encode μ ν (D.q₀ n T)) ≤ B*n)
    (hl : √t*nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ B*n) :
    τ*D.signal r ≤ payoff u η c B := by
  have hp : Ent.ProductBound μ ν T (Signs.jointCost u η c) := Ent.from_input hi
  have he := D.test_entropy hp hp.pos.le ha.step.le n τ F v H
  have hu := he.trans (mul_le_mul_of_nonneg_left (h.charge_bound ha hg
    (h.correction ha hv hr hl)) hp.pos.le)
  have hh := D.mean_error hg ha.step.le ha.tail ha.taylor ((h.small τ).trans ha.small)
  have hb := mul_nonneg (div_pos (by norm_num : (0:ℝ) < 2) hi.tests.param).le hi.power.le
  have hw := (compare_weight (H := H) (w := D.test n τ ε F v H ν)
    hi.size hi.tests.centred μ ε τ).trans (add_le_add hu (mul_le_mul_of_nonneg_left hh hb))
  have ht := zero_lt_one.trans_le ha.amplitude
  have hj := trace_payoff (Y := H) (Z := D.q₀ n T) hi.budget.le hi.op
  rw [D.linear_signal n (hi.power.trans_le hi.low) hx] at hj
  have hs := ha.step
  have hn := hi.power
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε*n by positivity)
  unfold payoff
  linarith only [hw,mul_le_mul_of_nonneg_left hj (show 0 ≤ ε*(2*τ) by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*ε*√(Weighted.cost u η c) by positivity)]

end Estimates

end Band

end Residual

end Subthree.Frob
