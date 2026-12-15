import Subthree.RunTrialProjection

/-! Finite projection tests suffice for all the regular rectangle prices. Each finite test may use a different projection. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}


variable {E : Projector R.Row}

structure ProjectionTest (E : Projector R.Row) (j : Bool) (t b : ℝ)
    (C : ℕ → ℝ) (m : ℕ) (ε : ℝ) (Q : R.RowMap i) (g : R.Row i → R.Col i → ℝ) : Prop where
  proj : IsProj Q
  capture : R.capture E j i Q ≤ ε
  nn : ∀ v y, 0 ≤ g v y
  powers : ∀ p ≤ m, powerAvg (R.rowWeights i) (R.columnWeights j i) g p ≤ C p
  cut : Top ((projectedTrial Q t g).error j) ((R.pwr i:ℝ)^2) ε
  entropy : (projectedTrial Q t g).excess j b ≤ ε

def ProjectionTests (R : Run P) (E : Projector R.Row) (j : Bool) (t b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U, ∃ Q : R.RowMap i, ∃ g, ProjectionTest E j t b C m ε Q g

theorem ProjectionTests.tilt (h : R.ProjectionTests E j t b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    R.Tilt (R.regularScore E) j t b := by
  obtain ⟨C,hc⟩ := h
  refine trials_tilt ⟨C,?_⟩
  intro m ε he
  filter_upwards [hc m ε he] with i hi
  obtain ⟨Q,g,hg⟩ := hi
  exact ⟨projectedTrial Q t g,hg.nn,hg.powers,projected_op hg.proj ht g,hg.cut,
    (projected_action hg.proj ht g E j).trans hg.capture,hg.entropy⟩

theorem tilts_of_projections (h : ∀ j (r : Ramsey.Ratio),
    R.ProjectionTests E j r.val (Regular.cost (R.limitingDen j) r.val)) :
    R.Tilts (R.regularScore E) :=
  fun j r => (h j r).tilt (ratio_bounds r)

end Subthree.Run
