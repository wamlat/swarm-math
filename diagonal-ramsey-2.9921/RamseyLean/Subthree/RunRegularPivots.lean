import Subthree.PietschChange

/-! Choose the regular law on an entire run of changing finite spaces. -/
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


lemma along_choice {X : ℕ → Type} (x : ∀ i, X i) {H : ∀ i, X i → Prop}
    (he : ∀ᶠ i in U, ∃ v, H i v) : ∃ v : ∀ i, X i, ∀ᶠ i in U, H i (v i) := by
  classical
  let v := fun i => if h : ∃ w, H i w then Classical.choose h else x i
  refine ⟨v,he.mono fun i hi => ?_⟩
  simp only [v,hi,↓reduceDIte]
  exact Classical.choose_spec hi

def regularCost (C : ℝ) (n : ℕ) := √(n:ℝ)*(6*C^2)

lemma regularCost_degree (C : ℝ) : Degree (regularCost C) (1/2) :=
  Degree.sqrt.right (Slow.constant _)

theorem regular_pivots (θ : ∀ i, Weights (R.Row i))
    (hz : ∀ᶠ i in U, ∀ v, ‖z i v‖ ≤ C) :
    ∃ τ : ∀ i, Weights (R.Row i), ∀ᶠ i in U,
      Ent.Density (τ i) (θ i) (regularCost C (R.pwr i)) ∧
      Ent.RegularLaw (τ i) (z i) (R.pwr i) := by
  apply along_choice θ (H := fun i v => Ent.Density v (θ i) (regularCost C (R.pwr i)) ∧
    Ent.RegularLaw v (z i) (R.pwr i))
  filter_upwards [R.pwr_limit.eventually (Ent.select_regular C),hz] with i hi hv
  exact hi (θ i) (z i) hv

end Subthree.Run
