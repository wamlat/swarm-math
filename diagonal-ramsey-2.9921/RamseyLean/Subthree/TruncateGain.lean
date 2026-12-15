import Subthree.BandTwelfth

/-! The gain kernel admits a bounded replacement at every cubic cutoff with reciprocal error. -/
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

def replacementCost (u η c a C : ℝ) :=
  let b := √(Weighted.cost u η c)
  let s := Ent.rate u η c
  b * (b*√(Weighted.momentBound a C 24 + Weighted.momentBound a C 48) +
    √(Weighted.momentBound s (2*exp 1) 12)) +
      √(Weighted.momentBound s (Weighted.rowBudget u η) 12)

theorem truncate_gain (h : Weighted.Input μ ν T n r u η c) (hx : kernel x = Weighted.gram ν T r)
    (hp : Prior μ x n d b a C) (ht : 1 ≤ t) :
    Approx μ μ (D.gain n (kernel x)) t (t^3) (replacementCost u η c a C) := by
  have ht' := zero_lt_one.trans_le ht
  have ha := h.tests.positive
  have hc := h.budget
  have hj : Weighted.Tests ν μ (Weighted.flip T) (Ent.rate u η c) (2*exp 1) :=
    fun _ hg => h.tests.col_exp hg
  have hk : Weighted.Tests μ ν (Weighted.flip (Weighted.flip T))
      (Ent.rate u η c) (Weighted.rowBudget u η) := fun _ hg => h.tests.row_exp hg
  have he := truncate_start ht
    (D.N_twelfth.trans (add_le_add (higher_prior hp 24) (higher_prior hp 48)))
  have hf := he.advance ht ht' (by nlinarith only [ht]) ha hj hc.le h.op
  rw [← sq] at hf
  have hg := hf.advance ht (sq_pos_of_pos ht') le_rfl ha hk hc.le (h.op.adj hc)
  have hr := h.power.trans_le h.low
  have hh := hg.shrink ht'.le (div_nonneg h.power.le hr.le) ((div_le_one hr).mpr h.low)
  rw [D.gain_factor n hx,show t^3=t^2*t by ring]
  exact hh


end Band

end Residual

end Subthree.Frob
