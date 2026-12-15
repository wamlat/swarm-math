import Subthree.RunColumnFactors

/-! Choose both column laws from the initial row law before regularizing the pivots. -/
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


def colPrice (R : Run P) (k : ℕ) (l : Bool) (n : ℕ) :=
  Pietsch.price (s.price l) R.δ R.c (logRestriction k n)

lemma colPrice_slow (R : Run P) (k : ℕ) (l : Bool) : Slow (R.colPrice k l) :=
  Pietsch.price_slow (slow_restriction k) _ _ _

def ColumnControl (R : Run P) (k i : ℕ) (π₀ : Weights (R.Row i))
    (γ₀ : Bool → Weights (R.Col i)) :=
  ∀ l, Pietsch.Control π₀ (R.columnWeights l i) (γ₀ l) ((R.x i).entries l)
    (R.colPrice k l (R.pwr i))

theorem column_laws (h : ∀ᶠ i in U, R.Candidate j t F D ξ M k i (Z i) (π₀ i) (θ i)) :
    ∃ Γ : ∀ i, Bool → Weights (R.Col i), ∀ᶠ i in U, R.ColumnControl k i (π₀ i) (Γ i) := by
  apply along_choice (fun i l => R.columnWeights l i)
    (H := fun i γ => R.ColumnControl k i (π₀ i) γ)
  filter_upwards [h,eventually_all.mpr R.matrix_input] with i hi hi'
  choose γ hγ using fun l => Pietsch.restricted (hi' l).tests hi.2.1
  exact ⟨γ,hγ⟩

end Subthree.Run
