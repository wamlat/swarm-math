import Subthree.WitnessColumnLog

/-! Uniform one-block mass error even on excluded rows. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def slotMass (i : ℕ) (r : Round R i) (v : Path R i) (u : R.Row i) :=
  Sampling.block (slots R i) r v (d.K i u)

lemma slotMass_error (hi : d.Ready i) (r : Round R i) (v : Path R i)
    (u : R.Row i) (hu : 0 < (d.σ i).mass u) :
    |d.slotMass i r v u - d.mass i u| ≤ eps (R.pwr i)^2 + hit (¬ d.Good i v u) := by
  by_cases hg : d.Good i v u
  · have he : d.slotMass i r v u = d.mass i u * d.blockWeight i r v u := by
      unfold slotMass blockWeight Sampling.block
      rw [← Weights.mean_scale]
      exact Ent.eq_mean _ fun b _ => (d.mass_w hi _ u hu).symm
    rw [he,← mul_sub_one,hit_zero (not_not.mpr hg),add_zero]
    exact d.mass_error i hg r
  have hm : d.slotMass i r v u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(slots R i).mean_nonneg fun _ => (d.K_range i u _).1,
      (slots R i).mean_le fun _ => (d.K_range i u _).2⟩
  rw [hit_one hg]
  obtain ⟨h₁,h₂⟩ := d.mass_range i u
  exact (abs_le.mpr ⟨by linarith only [hm.1,h₂],by linarith only [hm.2,h₁]⟩ :
    |d.slotMass i r v u - d.mass i u| ≤ 1).trans (le_add_of_nonneg_left (sq_nonneg _))


end DeletionWitness

end Subthree.Run
