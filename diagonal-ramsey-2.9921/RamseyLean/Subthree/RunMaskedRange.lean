import Subthree.RunMaskedMean

/-! The normalized pivot lies in the unit interval. A masked test separates into its pivot and score averages. -/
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


lemma maskedPivot_mem (R : Run P) (j : Bool) (t : ℝ) (hf : 0 < F)
    (i : ℕ) (Y : R.Keeps i) (u v : R.Row i) :
    R.maskedPivot j t F i Y u v ∈ Set.Icc (0:ℝ) 1 := by
  unfold maskedPivot
  split
  · exact ⟨le_min zero_le_one (div_nonneg (exp_pos _).le hf.le),min_le_left _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma mean_corrected (R : Run P) (j : Bool) (t F : ℝ) (i : ℕ)
    (Y : R.Keeps i) (σ ρ : Weights (R.Row i)) :
    σ.mean (fun u => ρ.mean (R.corrected j t F i Y u)) =
      σ.mean (fun u => ρ.mean (R.maskedPivot j t F i Y u)) -
      σ.mean (fun u => ρ.mean (R.maskedScore j t i Y u)) := by
  unfold corrected
  simp only [Weights.mean_sub]

def logRestriction (k : ℕ) (n : ℕ) := ((k+2:ℕ):ℝ) * log n

lemma slow_restriction (k : ℕ) : Slow (logRestriction k) :=
  (Slow.constant _).mul slow_log

end Subthree.Run
