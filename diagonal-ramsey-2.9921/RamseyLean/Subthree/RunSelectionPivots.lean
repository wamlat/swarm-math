import Subthree.RunSelectionCost

/-! Any subsequent pivot law supported on the selected vertices still has a large corrected average. -/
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


def Excess (R : Run P) (j : Bool) (t F D : ℝ) (i : ℕ) (Y : R.Keeps i)
    (σ ρ : Weights (R.Row i)) :=
  D ≤ σ.mean (fun u => ρ.mean (R.corrected j t F i Y u))

lemma high_pivot_law (hf : 0 < F) (hd : 0 ≤ D) (he : 0 < ξ)
    (hs : ∀ u v, |R.maskedScore j t i Y u v| ≤ R.maskBound i)
    (hr : Ent.Density ρ₀ (R.rowWeights i) a)
    (h : R.Excess j t F (D+5*ξ) i Y σ₀ ρ₀) :
    ∃ θ, Ent.Density θ (R.rowWeights i) (R.selectCost ξ (R.pwr i) + a) ∧
      ∀ ρ, Ent.AC ρ θ → R.Excess j t F (D+4*ξ) i Y σ₀ ρ := by
  let H := R.corrected j t F i Y
  let q := fun v => σ₀.mean (fun u => H u v)
  have hu (v) : q v ≤ 1 + R.maskBound i := σ₀.mean_le fun u => corrected_upper hf hs u v
  have hh : D+5*ξ ≤ ρ₀.mean q := by
    unfold Excess at h
    rw [Weights.mean_comm] at h
    exact h
  obtain ⟨θ,hθ,hθ'⟩ := high_law hd he (by have := R.maskBound_nn i; positivity) hu hh hr
  refine ⟨θ,greater_density hθ (add_le_add (R.selectCost_bound he i) le_rfl),?_⟩
  intro ρ hρ
  unfold Excess
  rw [Weights.mean_comm]
  exact hθ' ρ hρ

end Subthree.Run
