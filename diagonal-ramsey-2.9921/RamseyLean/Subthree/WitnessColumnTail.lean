import Subthree.WitnessRise

/-! The two-stage experiment controls the mass of each column product outside a tiny event. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma rise_bounds (l : Bool) : ∀ᶠ i in U,
    d.rise l (R.pwr i) ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [d.ready,R.matrix_input l,
    ((d.rise_rapid l).zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)] with i hi hL he
  refine ⟨?_,he⟩
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (Growth.cutoff_nn hL.tests (d.pathDensity_nn hi)
      (mul_nonneg (one_div_pos.mpr R.hc).le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
      (R.pwr_pos i).le)

def overflow (i : ℕ) (l : Bool) (x : Outcome R i) :=
  1+d.rise l (R.pwr i) < d.Z i l x

theorem Z_tail (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (fun x => hit (d.overflow i l x)) ≤ growthRisk (R.pwr i) := by
  filter_upwards [d.ready,R.matrix_input l,d.rise_bounds l] with i hi hL hk law hl
  rw [experiment,joint_swap]
  apply (choices R i).mean_le
  intro a
  have ht := Growth.mass_tail (k := rounds (R.pwr i)) (N := count R i)
    (D := d.pathDensity (R.pwr i)) (π₀ := law) (b := √(R.pwr i:ℝ)) hL.tests (hl.process.change hi.restricted.2)
    (d.mask_mem i l) (one_div_pos.mpr R.hc).le (d.H_range i l) (d.pathDensity_nn hi)
    (R.pwr_pos i) (d.growth_tilt i l) (Real.sqrt_nonneg _)
    (positions_injective a) hk.2
  exact ht


end DeletionWitness

end Subthree.Run
