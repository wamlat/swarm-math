import Subthree.RunTrialErrors

/-! Sufficient tests before clipping. The high moments and entropy concern the clipped values. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}

variable {E : Projector R.Row} {M : ℝ}

def clipTrial (M : ℝ) (f : R.Row i → R.Col i → ℝ) (v : R.Row i) (y : R.Col i) :=
  max 0 (min (f v y) M)

structure PolynomialTest (E : Projector R.Row) (j : Bool) (t b : ℝ)
    (C : ℕ → ℝ) (m : ℕ) (ε M : ℝ) (Q : R.RowMap i) (f : R.Row i → R.Col i → ℝ) : Prop where
  proj : IsProj Q
  capture : R.capture E j i Q ≤ ε
  powers : ∀ p ≤ m, powerAvg (R.rowWeights i) (R.columnWeights j i) (clipTrial M f) p ≤ C p
  cut : Top ((projectedTrial Q t f).error j) ((R.pwr i:ℝ)^2) (ε/4)
  clipping : Mixed.err (R.rowWeights i) (R.columnWeights j i)
    (fun v y => clipTrial M f v y - f v y) ≤ ε/4
  prices : ∀ w : R.Row i → ℝ, (∀ v, w v ∈ Set.Icc (0:ℝ) 1) →
    (projectedTrial Q t (clipTrial M f)).priceTest j b w ≤ ε

theorem PolynomialTest.clipped {Q : R.RowMap i} {f : R.Row i → R.Col i → ℝ}
    (h : PolynomialTest E j t b C m ε M Q f) :
    ProjectionTest E j t b C m ε Q (clipTrial M f) :=
  ⟨h.proj,h.capture,fun _ _ => le_max_left _ _,h.powers,
    trial_error_le h.cut h.clipping,(Trial.price_iff _).mpr h.prices⟩

def PolynomialTests (R : Run P) (E : Projector R.Row) (j : Bool) (t b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U, ∃ M : ℝ, ∃ Q : R.RowMap i, ∃ f, PolynomialTest E j t b C m ε M Q f

theorem PolynomialTests.project (h : R.PolynomialTests E j t b) : R.ProjectionTests E j t b := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,?_⟩
  intro m ε he
  filter_upwards [hc m ε he] with i hi
  obtain ⟨M,Q,f,hf⟩ := hi
  exact ⟨Q,clipTrial M f,hf.clipped⟩

end Subthree.Run
