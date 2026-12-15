import Subthree.RunPositionTest

/-! In the two-stage limit the overlap can be replaced by the removed score in every admissible test. -/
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
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}

theorem PositionTest.rest (ht : R.PositionTest T S H) (h : T.μ = R.rowWeights)
    (g : S.μ = R.rowWeights) (j : Bool) :
    R.Against T S (R.rest S j) H :=
  ht _ (rest_weak h g j) (rest_square h g j)

theorem PositionTest.replace (ht : R.PositionTest T S H) (h : T.μ = R.rowWeights)
    (g : S.μ = R.rowWeights) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ i in U, |R.hitMean T S
      (fun i l w v => R.lost S j k i l w v * H i l w v) i -
        R.hitMean T S (fun i l w v => R.overlapScore j i w v * H i l w v) i| < ε := by
  filter_upwards [(ht.rest h g j).small he] with k hk
  filter_upwards [hk] with i hi
  rw [abs_sub_comm]
  simpa only [Run.rest,hitMean,sub_mul,onHits_sub] using hi

end Subthree.Run
