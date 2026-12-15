import Subthree.LossTotal

/-! The full squared overlap summed over matched positions has bounded expectation. -/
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
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}

def hitMean (R : Run P) (T S : Lists R.Row A R.pwr)
    (K : ∀ i, A i → R.Row i → R.Row i → ℝ) (i : ℕ) :=
  onHits (R.rowWeights i) (T.f i) (S.f i) (K i)

lemma hit_overlap_bounded (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    Bounded (R.hitMean T S (fun i _ v w => R.overlapScore j i v w ^ 2)) := by
  have hs := T.count_square S (g.trans h.symm)
  rw [h] at hs
  apply Bounded.mono (Bounded.add hs (R.overlap_fourth j))
  filter_upwards [T.valid,S.valid] with i hu hv
  rw [hitMean,abs_of_nonneg (onHits_nonneg _ hu.nonneg hv.nonneg (fun _ _ _ => sq_nonneg _)),
    onHits_plain,← Weights.mean_add]
  apply Weights.mean_mono
  intro w
  change T.matchKernel S i w.1 w.2 * flatten (R.overlapScore j) i w ^ 2 ≤ _
  generalize T.matchKernel S i w.1 w.2 = x
  generalize flatten (R.overlapScore j) i w ^ 2 = y
  nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

end Subthree.Run
