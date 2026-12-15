import Subthree.RunBoundedAverages

/-! Sufficient bounded scalar inequalities on a fixed truncation, cap and auxiliary error cutoff. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable {v : R.Row i → R.Col i → ℝ} {N L : ℝ} {φ : ℝ → ℝ}

structure TrialBounds (j : Bool) (b : ℝ) (C : ℕ → ℝ) (m : ℕ) (ε N L : ℝ)
    (v : R.Row i → R.Col i → ℝ) : Prop where
  powers : ∀ p ≤ m, trialAverage j (fun _ => 1) v (fun z => (clipped N z)^(2*p)) ≤ C p
  loss : trialAverage j (fun _ => 1) v (cappedError N L) ≤ ε/8
  prices : ∀ w : R.Row i → ℝ, (∀ x, w x ∈ Set.Icc (0:ℝ) 1) →
    trialAverage j w v (fun z => Ent.xlog (clipped N z)) - (R.rowWeights i).mean w * b ≤ ε

lemma TrialBounds.build {Q : R.RowMap i} (h : TrialBounds j b C m ε N L v)
    (hN : 0 ≤ N) (hL : 0 < L)
    (h₄ : L⁻¹ * powerAvg (R.rowWeights i) (R.columnWeights j i) v 2 ≤ ε/8)
    (hp : IsProj Q) (hc : R.capture E j i Q ≤ ε)
    (ht : Residual.Retain.Top ((projectedTrial Q t v).error j) ((R.pwr i:ℝ)^2) (ε/4)) :
    PolynomialTest E j t b C m ε N Q v := by
  refine ⟨hp,hc,fun p hpm => ?_,ht,?_,fun w hw => ?_⟩
  · rw [powerAverage]
    exact h.powers p hpm
  · exact (errorAverage v hN hL).trans ((add_le_add h.loss h₄).trans_eq (by ring))
  rw [priceAverage]
  exact h.prices w hw

end Subthree.Run
