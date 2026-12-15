import Subthree.RunSelectionPivots

/-! Choose rows on which the unnormalized pivot average is bounded away from zero. -/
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


def Placed (R : Run P) (j : Bool) (t F D ξ : ℝ) (i : ℕ) (Y : R.Keeps i)
    (σ₀ σ ρ : Weights (R.Row i)) :=
  Ent.Density σ σ₀ (log ξ⁻¹) ∧
    (∀ u, 0 < σ.mass u → ξ ≤ ρ.mean (R.maskedPivot j t F i Y u)) ∧
    R.Excess j t F (D+2*ξ) i Y σ ρ

lemma excess_iff :
    R.Excess j t F D i Y σ₀ ρ₀ ↔
      D ≤ σ₀.mean (fun u => ρ₀.mean (R.maskedPivot j t F i Y u) -
        ρ₀.mean (R.maskedScore j t i Y u)) := by
  rw [Excess,mean_corrected,Weights.mean_sub]

lemma high_row_choice (hf : 0 < F) (hd : 0 ≤ D) (he : 0 < ξ)
    (hn : σ₀.mean (fun u => max (-(ρ₀.mean (R.maskedScore j t i Y u))) 0) ≤ ξ)
    (h : R.Excess j t F (D+4*ξ) i Y σ₀ ρ₀) :
    ∃ σ, R.Placed j t F D ξ i Y σ₀ σ ρ₀ := by
  have hr : Ent.Density σ₀ σ₀ 0 := ⟨le_rfl,fun _ => by simp⟩
  obtain ⟨σ,hσ,hp,hq⟩ := high_row_law hd he
    (fun u => ρ₀.mean_le fun v => (R.maskedPivot_mem j t hf i Y u v).2)
    hn (excess_iff.mp h) hr
  rw [add_zero] at hσ
  exact ⟨σ,hσ,hp,excess_iff.mpr hq⟩

end Subthree.Run
