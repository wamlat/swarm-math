import Subthree.WitnessMargin

/-! Section 40. The two bounds for the same sampled continuation are incompatible. Every graph run has the required deleted prices. -/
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


theorem DeletionWitness.impossible (d : R.DeletionWitness) : False := by
  obtain ⟨C,hc⟩ := d.earned_upper
  obtain ⟨i,⟨law,hl⟩,hu,hd,he⟩ :=
    (d.sample.and (hc.and (d.earned_lower.and (d.gap_dominates (C+d.normalizationCost))))).exists
  linarith only [hu law hl,hd law hl,he]

theorem deletions (R : Run P) : R.Deletions := by
  by_contra hh
  obtain ⟨d⟩ := deletion_witness hh
  exact d.impossible

end Subthree.Run
