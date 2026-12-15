import Subthree.RunRegularPivots

/-! Choose high rows only after making the pivot law regular for the prescribed bounded vectors. -/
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

variable {I : ℕ → Type} [∀ i, Fintype (I i)] {z : ∀ i, R.Row i → Vec (I i)} {C : ℝ}


theorem place_regular (h : ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Z i) (π₀ i) (θ i))
    (ht : 0 ≤ t) (hf : 1 ≤ F) (hd : 0 ≤ D) (he : 0 < ξ)
    (hz : ∀ᶠ i in U, ∀ v, ‖z i v‖ ≤ C) :
    ∃ μ₁ τ : ∀ i, Weights (R.Row i), ∀ᶠ i in U,
      R.SmallDeletion i (Z i) M ∧ R.Placed j t F (D/F) ξ i (Z i) (π₀ i) (μ₁ i) (τ i) ∧
      R.RestrictedPair (fun n => log ξ⁻¹ + logRestriction k n)
        (R.pivotBudget ξ k (regularCost C)) i (μ₁ i) (τ i) ∧
      Ent.RegularLaw (τ i) (z i) (R.pwr i) := by
  obtain ⟨τ,hτ⟩ := regular_pivots θ hz
  obtain ⟨μ₁,hμ⟩ := place_sequence h ht hf hd he (regularCost_degree C)
    (τ := τ) (hτ.mono fun _ hs => hs.1)
  refine ⟨μ₁,τ,?_⟩
  filter_upwards [hμ,hτ] with i hi hs
  exact ⟨hi.1,hi.2.1,hi.2.2,hs.2⟩

end Subthree.Run
