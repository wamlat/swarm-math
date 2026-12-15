import Subthree.WitnessAverageAllowance

/-! The mean majorant has degree at most minus six hundredths, while the pattern length has degree one twentieth. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma cubic_degree : Degree d.cubic (-(6/100)) := by
  have hh := ((d.radius_degree.mul d.radius_degree).mul d.radius_degree).left
    ((Slow.constant (exp 1)).mul (rounds_slow.pow 3))
  norm_num at hh ⊢
  have h3 (x : ℝ) : x ^ 3 = x*x*x := by ring
  unfold cubic
  simpa only [h3] using hh

lemma linear_degree : Degree d.linearCost (-(2/100)) := by
  have hh := d.radius_degree.left (rounds_slow.mul (Slow.constant (exp 1+1)))
  norm_num at hh ⊢
  exact hh

lemma ceiling_slow : Slow d.ceiling :=
  (((d.cubic_degree.weaken (by norm_num : -(6/100:ℝ) ≤ 0)).add
    (d.linear_degree.weaken (by norm_num))).add (coarse_slow _).degree).add rounds_slow.degree

lemma allowance_degree : Degree d.meanAllowance (-(6/100)) :=
  ((d.cubic_degree.add ((d.linear_degree.mul (eps_degree 45)).weaken (by norm_num))).add
    ((((eps_degree 30).scale 2).left (coarse_slow _)).weaken (by norm_num))).add
    (((eps_degree 49).left rounds_slow).weaken (by norm_num))


end DeletionWitness

end Subthree.Run
