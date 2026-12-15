import Subthree.SamplingBinaryEntropy

/-! Neighborhood masses approach the limiting density uniformly in the pivot. The binary entropy converges uniformly as well. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def theta (l : Bool) := mixing d.j d.t l
def pivotJ (l : Bool) := Subthree.J (R.limitingDen l) (d.theta l)

lemma theta_mem (l : Bool) : d.theta l ∈ Set.Icc (0:ℝ) 1 :=
  mixing_range d.j l ⟨d.range.1,d.range.2.le⟩

lemma J_continuous (l : Bool) :
    ContinuousAt (fun x => Subthree.J x (d.theta l)) (R.limitingDen l) := by
  have hn : R.limitingDen l ≤ 1 := le_of_tendsto' (R.den_limit l) fun i => (R.den_bounds l i).2
  have hp := R.limitingDen_pos l
  have he : 1 + d.theta l * (1-R.limitingDen l)/R.limitingDen l ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (d.theta_mem l).1 (sub_nonneg.mpr hn)) hp.le)).ne'
  unfold Subthree.J
  fun_prop (disch := first | exact he | exact hp.ne')

lemma J_uniform (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ∀ v, |Subthree.J (R.blockMass l i v) (d.theta l) - d.pivotJ l| ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (d.J_continuous l) ε he
  have hx := R.error_zero.mono_left Nat.hyperfilter_le_atTop
  have hu := hx.add ((R.den_limit l).sub (tendsto_const_nhds (x := R.limitingDen l))).abs
  rw [sub_self,abs_zero,zero_add] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with i hi v
  have hh : dist (R.blockMass l i v) (R.limitingDen l) < δ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans
      (add_le_add (R.mass_close l i v) le_rfl)) hi
  simpa only [Real.dist_eq,pivotJ] using (ht hh).le


end DeletionWitness

end Subthree.Run
