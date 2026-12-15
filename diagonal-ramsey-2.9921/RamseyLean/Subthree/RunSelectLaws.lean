import Subthree.RunObservedPivots

/-! Section 35. Simultaneous choice of the row, pivot, and two column laws on the graph run. -/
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

variable {Γ : ∀ i, Bool → Weights (R.Col i)} {γ₀ : Bool → Weights (R.Col i)}


structure Selected (R : Run P) (j : Bool) (t F D ξ M : ℝ) (k i : ℕ)
    (Y : R.Keeps i) (π₀ σ ρ : Weights (R.Row i)) (γ₀ : Bool → Weights (R.Col i)) : Prop where
  small : R.SmallDeletion i Y M
  columns : R.ColumnControl k i π₀ γ₀
  rows : R.Placed j t F (D/F) ξ i Y π₀ σ ρ
  restricted : R.RestrictedPair (fun n => log ξ⁻¹ + logRestriction k n)
    (R.chosenRate ξ k) i σ ρ
  law : Ent.RegularLaw ρ (R.pivotVector j t F i Y π₀ γ₀) (R.pwr i)

theorem select_laws (h : ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Z i) (π₀ i) (θ i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F) (hd : 0 ≤ D) (he : 0 < ξ) :
    ∃ (μ₁ τ : ∀ i, Weights (R.Row i)) (Γ : ∀ i, Bool → Weights (R.Col i)),
      ∀ᶠ i in U, R.Selected j t F D ξ M k i (Z i) (π₀ i) (μ₁ i) (τ i) (Γ i) := by
  obtain ⟨Γ,hΓ⟩ := column_laws h
  obtain ⟨μ₁,τ,hh⟩ := place_regular h ht.1 hf hd he
    (I := fun i => Features.Space (R.Row i) (R.Col i))
    (z := fun i => R.pivotVector j t F i (Z i) (π₀ i) (Γ i))
    (Eventually.of_forall fun i => R.pivotVector_bound j ht hf i _ _ _)
  refine ⟨μ₁,τ,Γ,?_⟩
  filter_upwards [hh,hΓ] with i hi hg
  exact ⟨hi.1,hg,hi.2.1,hi.2.2.1,hi.2.2.2⟩

end Subthree.Run
