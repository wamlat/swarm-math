import Subthree.SelectionPivots

/-! The cost of restricting to the high pivot event is bounded by a constant plus the logarithm of the graph power. -/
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

open Rates
variable {f g : ℕ → ℝ}

variable {Y : R.Keeps i} {σ₀ ρ₀ : Weights (R.Row i)}

variable {ξ : ℝ}


def selectCost (R : Run P) (ξ : ℝ) (n : ℕ) :=
  log ((1 + 2*(2/R.c)^2) / ξ) + log n

lemma selectCost_slow (R : Run P) (ξ : ℝ) : Slow (R.selectCost ξ) :=
  (Slow.constant _).add slow_log

lemma selectCost_bound (R : Run P) (he : 0 < ξ) (i : ℕ) :
    log (ξ / (1 + R.maskBound i))⁻¹ ≤ R.selectCost ξ (R.pwr i) := by
  have hn := R.pwr_pos i
  have hn' : (1:ℝ) ≤ R.pwr i := by
    have hv : 0 < R.pwr i := Nat.cast_pos.mp hn
    exact_mod_cast (show 1 ≤ R.pwr i from hv)
  have hp := R.maskBound_nn i
  rw [inv_div,selectCost,← log_mul (by positivity) hn.ne']
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div,maskBound,add_mul,one_mul]
  exact div_le_div_of_nonneg_right (add_le_add hn' le_rfl) he.le

lemma corrected_upper (hf : 0 < F) (hs : ∀ u v, |R.maskedScore j t i Y u v| ≤ R.maskBound i)
    (u v : R.Row i) :
    R.corrected j t F i Y u v ≤ 1 + R.maskBound i := by
  rw [corrected,sub_eq_add_neg]
  exact add_le_add (R.maskedPivot_mem j t hf i Y u v).2
    ((neg_le_abs _).trans (hs u v))

end Subthree.Run
