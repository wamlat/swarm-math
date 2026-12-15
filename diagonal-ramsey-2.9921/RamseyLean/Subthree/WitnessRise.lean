import Subthree.GrowthRates

/-! The graph factors are admissible affine tilts, and every slot choice gives an injective sampling schedule. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def pathDensity (n : ℕ) := (eps n ^ 6)⁻¹ + R.chosenRate d.ξ d.exponent n

lemma pathDensity_degree : Degree d.pathDensity (1/2) :=
  ((eps_inv_degree 6).weaken (by norm_num : (1/100:ℝ)*(6:ℕ) ≤ 1/2)).add
    (R.chosenRate_degree _ _)

def rise (l : Bool) := Rates.increase d.pathDensity (s.price l) R.δ R.c (1/R.c)

lemma rise_rapid (l : Bool) : Rapid (d.rise l) :=
  increase_rapid d.pathDensity_degree _ _ _ _

lemma growth_tilt (i : ℕ) (l : Bool) : Growth.Tilt ((R.x i).entries l) (d.H i l) (R.pwr i) := by
  obtain ⟨f,hf,hh⟩ := d.bias_ratio i l
  exact ⟨f,hf,fun u y => congrArg (1+·) (hh u y)⟩

def positions (a : Choice R i) (r : Round R i) : Fin (count R i) := index r (a r)

lemma positions_injective (a : Choice R i) : Function.Injective (positions a) := by
  intro r t ht
  by_contra hn
  exact Sampling.distinct hn (a r) (a t) ht

lemma pathDensity_nn (hi : d.Ready i) : 0 ≤ d.pathDensity (R.pwr i) :=
  add_nonneg (inv_nonneg.mpr (by positivity)) hi.restricted.2.nn


end DeletionWitness

end Subthree.Run
