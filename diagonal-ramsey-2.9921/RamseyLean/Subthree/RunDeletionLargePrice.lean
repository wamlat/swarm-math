import Subthree.RunMaskedRange

/-! The entire masked price inequality when the price is at least the cap. -/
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


lemma maskedPivot_upper (R : Run P) (j : Bool) (t : ℝ) (hf : 0 < F)
    (i : ℕ) (Y : R.Keeps i) (σ ρ : Weights (R.Row i)) :
    σ.mean (fun u => ρ.mean (R.maskedPivot j t F i Y u)) ≤ 1 := by
  apply (σ.mean_mono (g := fun _ => 1) _).trans_eq (σ.mean_const 1)
  intro u
  exact (ρ.mean_mono (fun v => (R.maskedPivot_mem j t hf i Y u v).2)).trans_eq (ρ.mean_const 1)

theorem deletion_of_cap (R : Run P) (j : Bool) (ht : 0 ≤ t) (hf : 0 < F) (hd : F ≤ D) :
    R.DeletionPrice j t F D := by
  intro k M ε he
  have hs := slow_restriction k
  have hg := hs.degree.weaken (show (0:ℝ) ≤ 1/2 by norm_num)
  filter_upwards [R.masked_mean j ht hs hg he] with i hi Y _ σ ρ hσ hρ
  have hm := hi σ ρ ⟨hσ,hρ⟩ Y
  rw [R.mean_corrected]
  have hk := R.maskedPivot_upper j t hf i Y σ ρ
  linarith only [hk,hm,(one_le_div hf).mpr hd]

end Subthree.Run
