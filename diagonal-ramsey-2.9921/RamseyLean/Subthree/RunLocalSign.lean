import Subthree.ListWeightedLocal

/-! Any observed local count gives a conditional lower bound against each original graph score. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}

theorem local_sign [∀ i, DecidableEq (A i)] {q : ∀ i, A i → Finset (A i) → Prop}
    {a : d.Ω → ℝ} (hu : T.Binary) (hv : S.Binary)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (ha : Observed R.rowWeights (d.sample E Z) (T.localCount S q) a)
    (hb : ∀ j, Measurable (b j)) (j : Bool) :
    ∀ᵐ u ∂d.ρ, 0 ≤ ∫ ω, a ω * (d.model hb).totalScore j ω ∂d.law E Z u := by
  have ht := Lists.local_nonneg (Y := d.sample E Z) (X := flatten (R.overlapScore j))
    (P := q) (a := a) (c := (d.model hb).totalScore j)
    hu hv (g.trans h.symm) R.pwr_limit d.nested
  rw [h] at ht
  refine ht (d.sample_meas E Z) ha (d.total_observed E Z hb j)
    (match_overlap_square j h g) ?_ ?_
  · intro r
    exact match_overlap_square (T := T.localList S r q) (S := T.rightStage S r) j h g
  intro r
  exact match_rectangle (T := T.localList S r q) (S := T.rightStage S r) j h g

end Subthree.Run
