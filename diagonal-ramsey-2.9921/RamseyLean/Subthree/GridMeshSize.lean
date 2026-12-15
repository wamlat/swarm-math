import Subthree.GridCharge

/-! Certified lower bounds on the exponential denominators at both
mesh sizes. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Arithmetic
open Numeric Kernel

open Overlaps.Cert (val S)
def pairDen : ℕ := 5600000000000
def soloDen : ℕ := 122000000
noncomputable def pairStep : ℝ := 92/1000
noncomputable def soloStep : ℝ := 145/1000

lemma pair_mem : pairStep ∈ Ioc (0:ℝ) 1 := by norm_num [pairStep]
lemma solo_mem : soloStep ∈ Ioc (0:ℝ) 1 := by norm_num [soloStep]

lemma denom_of_check {D x : ℕ} {h : ℝ}
    (hc : (num D+1).le (expBelow x) = true) (hπ : val x ≤ 2*π*(theta/h)) :
    (D:ℝ) ≤ exp (2*π*(theta/h))-1 := by
  have he := (Q.le_iff.mp hc).trans ((below_sound x).trans (exp_le_exp.mpr hπ))
  rwa [Q.add,Q.num_v,Q.one,← le_sub_iff_add_le] at he

theorem pair_denom : (pairDen:ℝ) ≤ exp (2*π*(theta/pairStep))-1 := by
  apply denom_of_check (x := 29360000000000)
  · decide +kernel
  norm_num [Overlaps.Cert.val,S,theta,pairStep]
  linarith only [Real.pi_gt_d20]

theorem solo_denom : (soloDen:ℝ) ≤ exp (2*π*(theta/soloStep))-1 := by
  apply denom_of_check (x := 18625000000000)
  · decide +kernel
  norm_num [Overlaps.Cert.val,S,theta,soloStep]
  linarith only [Real.pi_gt_d20]


end Arithmetic

end Sampling

end Subthree.Marginal.Extreme
