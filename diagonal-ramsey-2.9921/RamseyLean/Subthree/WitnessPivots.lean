import Subthree.FeatureProbe

/-! The selected edge weights and their normalization, defined on all rows including those outside the support. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def K (i : ℕ) := R.maskedPivot d.j d.t d.F i (d.masks i)

def mass (i : ℕ) (u : R.Row i) := (d.ρ i).mean (d.K i u)

def multiplier (i : ℕ) (u : R.Row i) := (max d.ξ (d.mass i u))⁻¹

def w (i : ℕ) (v u : R.Row i) := d.multiplier i u * d.K i u v

def H (i : ℕ) (l : Bool) := R.columnFactor d.j d.t i l

def obs (i : ℕ) := R.pivotVector d.j d.t d.F i (d.masks i) (d.initial i) (d.γ i)

lemma F_pos : 0 < d.F := zero_lt_one.trans_le d.cap

lemma K_range (i : ℕ) (u v : R.Row i) : d.K i u v ∈ Set.Icc (0:ℝ) 1 :=
  R.maskedPivot_mem d.j d.t d.F_pos i _ _ _

lemma mass_range (i : ℕ) (u : R.Row i) : d.mass i u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(d.ρ i).mean_nonneg fun v => (d.K_range i u v).1,
   (d.ρ i).mean_le fun v => (d.K_range i u v).2⟩

lemma multiplier_range (i : ℕ) (u : R.Row i) :
    d.multiplier i u ∈ Set.Icc (0:ℝ) d.ξ⁻¹ :=
  ⟨(inv_pos.mpr (d.pos.trans_le (le_max_left _ _))).le,inv_anti₀ d.pos (le_max_left _ _)⟩

lemma w_range (i : ℕ) (v u : R.Row i) : d.w i v u ∈ Set.Icc (0:ℝ) d.ξ⁻¹ :=
  ⟨mul_nonneg (d.multiplier_range i u).1 (d.K_range i u v).1,
    (mul_le_of_le_one_right (d.multiplier_range i u).1 (d.K_range i u v).2).trans
      (d.multiplier_range i u).2⟩

lemma H_range (i : ℕ) (l : Bool) (v : R.Row i) (y : R.Col i) :
    d.H i l v y ∈ Set.Icc (0:ℝ) (1/R.c) :=
  R.columnFactor_mem d.j ⟨d.range.1,d.range.2.le⟩ i l v y


end DeletionWitness

end Subthree.Run
