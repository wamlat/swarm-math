import Subthree.WitnessColumnTail

/-! Deterministic bounds for the two shorter-clique products and their masses. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def envelope (n : ℕ) := exp (d.width * rounds n)

lemma envelope_ge (n : ℕ) : 1 ≤ d.envelope n :=
  Real.one_le_exp_iff.mpr (mul_nonneg d.width_pos.le (Nat.cast_nonneg _))

lemma column_range (i : ℕ) (l : Bool) (x : Outcome R i) (y : R.Col i) :
    d.column i l x y ∈ Set.Icc (0:ℝ) (d.envelope (R.pwr i)) := by
  have hc : 1/R.c ≤ d.width := by
    unfold width
    linarith only [(inv_pos.mpr d.pos).le]
  exact Growth.column_range (X := d.H i l) (d.mask_mem i l) d.width_pos.le
    (fun t z => ⟨(d.H_range i l t z).1,(d.H_range i l t z).2.trans hc⟩)
      (positions x.2) univ x.1 y

lemma W_range (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.W i x u ∈ Set.Icc (0:ℝ) (d.envelope (R.pwr i)) := by
  have hc : d.ξ⁻¹ ≤ d.width :=
    le_add_of_nonneg_left (add_nonneg zero_le_one (one_div_pos.mpr R.hc).le)
  exact Growth.column_range (X := d.w i) (d.goodMass_mem i x.1) d.width_pos.le
    (fun t z => ⟨(d.w_range i t z).1,(d.w_range i t z).2.trans hc⟩)
      (positions x.2) univ x.1 u

lemma A_range (i : ℕ) (x : Outcome R i) : d.A i x ∈ Set.Icc (0:ℝ) (d.envelope (R.pwr i)) :=
  ⟨(d.σ i).mean_nonneg fun u => (d.W_range i x u).1,(d.σ i).mean_le fun u => (d.W_range i x u).2⟩

lemma Z_range (i : ℕ) (l : Bool) (x : Outcome R i) :
    d.Z i l x ∈ Set.Icc (0:ℝ) (d.envelope (R.pwr i)) :=
  ⟨(R.columnWeights l i).mean_nonneg fun y => (d.column_range i l x y).1,
    (R.columnWeights l i).mean_le fun y => (d.column_range i l x y).2⟩


end DeletionWitness

end Subthree.Run
