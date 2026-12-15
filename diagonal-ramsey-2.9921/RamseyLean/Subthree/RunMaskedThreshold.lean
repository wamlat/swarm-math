import Subthree.RunMaskedSize

/-! The exponential row atom bound is smaller than each fixed inverse power of the graph power. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}


lemma pwr_pos (R : Run P) (i : ℕ) : 0 < (R.pwr i:ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_lt_of_lt (R.x i).K.hn)

lemma pwr_le (R : Run P) (i : ℕ) : (R.pwr i:ℝ) ≤ R.γ * (R.x i).N := by
  rw [pwr,R.power i]
  exact Nat.floor_le (mul_nonneg R.hg.le (Nat.cast_nonneg _))

def threshold (R : Run P) (k i : ℕ) := ((R.pwr i:ℝ) ^ (k+2))⁻¹

lemma threshold_pos (R : Run P) (k i : ℕ) : 0 < R.threshold k i :=
  inv_pos.mpr (pow_pos (R.pwr_pos i) _)

lemma threshold_atoms (R : Run P) (k : ℕ) :
    ∀ᶠ i in U, ∀ v, (R.rowWeights i).mass v ≤ R.threshold k i := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp R.grows
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k+2:ℕ):ℝ) R.c R.hc).comp
    hn).const_mul (2*R.γ^(k+2))
  rw [mul_zero] at h
  filter_upwards [large (h.eventually (ge_mem_nhds zero_lt_one))] with i hi v
  simp only [Function.comp_apply,Real.rpow_natCast] at hi
  apply (R.row_atom i v).trans
  rw [threshold,← one_div,le_div_iff₀ (pow_pos (R.pwr_pos i) _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (R.pwr_pos i).le (R.pwr_le i) (k+2)) (by positivity)) ?_
  rw [mul_pow]
  apply le_trans _ hi
  exact le_of_eq (by ring)

end Subthree.Run
