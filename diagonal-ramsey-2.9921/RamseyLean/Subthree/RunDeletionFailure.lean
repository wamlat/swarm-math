import Subthree.RunSelectionRows

/-! Failure of the uniform price supplies a fixed positive gap on a sequence of graphs and a law supported on the high pivots. -/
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


def Candidate (R : Run P) (j : Bool) (t F D ξ M : ℝ) (k i : ℕ)
    (Y : R.Keeps i) (σ θ : Weights (R.Row i)) :=
  R.SmallDeletion i Y M ∧
    Ent.Density σ (R.rowWeights i) (logRestriction k (R.pwr i)) ∧
    Ent.Density θ (R.rowWeights i) (R.selectCost ξ (R.pwr i)+logRestriction k (R.pwr i)) ∧
    ∀ ρ, Ent.AC ρ θ → R.Excess j t F (D/F+4*ξ) i Y σ ρ

theorem failure_gap (h : ¬ R.DeletionPrice j t F D) :
    ∃ (k : ℕ) (M ξ : ℝ), 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ i in U,
      ∃ (Y : R.Keeps i) (σ ρ : Weights (R.Row i)), R.SmallDeletion i Y M ∧
      R.RestrictedPair (logRestriction k) (logRestriction k) i σ ρ ∧
      R.Excess j t F (D/F+5*ξ) i Y σ ρ := by
  unfold DeletionPrice at h
  push Not at h
  obtain ⟨k,M,ε,he,h⟩ := h
  let ξ := min (ε/5) (1/2)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨k,M,ξ,hξ,hξ',?_⟩
  filter_upwards [h] with i hi
  obtain ⟨Y,hy,hh⟩ := hi
  unfold DeletionTest at hh
  push Not at hh
  obtain ⟨σ,ρ,hs,hr,hf⟩ := hh
  refine ⟨Y,σ,ρ,hy,⟨hs,hr⟩,?_⟩
  apply le_trans _ hf.le
  exact add_le_add le_rfl (by linarith only [show ξ ≤ ε/5 from min_le_left _ _])

end Subthree.Run
