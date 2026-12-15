import Subthree.RunPivotRestriction

/-! After the regular pivot law has been chosen, select the high rows coherently along the same run. -/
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

variable {Z : ∀ i, R.Keeps i} {π₀ θ μ₁ τ : ∀ i, Weights (R.Row i)}


theorem place_sequence (h : ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Z i) (π₀ i) (θ i))
    (ht : 0 ≤ t) (hf : 1 ≤ F) (hd : 0 ≤ D) (he : 0 < ξ) (hg : Degree g (1/2))
    (hr : ∀ᶠ i in U, Ent.Density (τ i) (θ i) (g (R.pwr i))) :
    ∃ μ₁ : ∀ i, Weights (R.Row i), ∀ᶠ i in U,
      R.SmallDeletion i (Z i) M ∧ R.Placed j t F (D/F) ξ i (Z i) (π₀ i) (μ₁ i) (τ i) ∧
      R.RestrictedPair (fun n => log ξ⁻¹ + logRestriction k n)
        (R.pivotBudget ξ k g) i (μ₁ i) (τ i) := by
  classical
  have hp := placement h ht hf hd he hg
  let H := fun i σ => R.Placed j t F (D/F) ξ i (Z i) (π₀ i) σ (τ i)
  have hc (i) : ∃ σ, (∃ σ, H i σ) → H i σ := by
    by_cases hi : ∃ σ, H i σ
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    exact ⟨π₀ i,fun hh => (hi hh).elim⟩
  choose μ₁ hm using hc
  refine ⟨μ₁,?_⟩
  filter_upwards [h,hp,hr] with i hi hi' hρ
  have hy := hm i (hi' (τ i) hρ)
  exact ⟨hi.1,hy,joint_density hy.1 hi.2.1,joint_density hρ hi.2.2.1⟩

end Subthree.Run
