import Subthree.RunUnionDeletion

/-! The error bound for each colour tends to zero in mean independently of the choice of representatives. -/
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
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

def unionError (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool) (k r i : ℕ)
    (w : Pair R.Row i) :=
  (2 / R.c)^2 * ((r:ℝ)^2 * R.commonLoss T S j k i w)

lemma unionError_nn (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool) (k r i : ℕ)
    (w : Pair R.Row i) : 0 ≤ R.unionError T S j k r i w :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (R.common_nn T S j k i w))

lemma unionError_zero (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (j : Bool) (k r : ℕ) :
    Tendsto (fun i => (draws R.rowWeights i).mean (R.unionError T S j k r i)) U (𝓝 0) := by
  have ht := ((common_zero h g j k).const_mul ((r:ℝ)^2)).const_mul ((2 / R.c)^2)
  rw [mul_zero,mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun i => by unfold unionError; simp only [Weights.mean_scale]

def splitScore (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k i : ℕ)
    {r : ℕ} (z : Fin r → A i) (w : Pair R.Row i) :=
  R.overlapScore j i w.1 w.2 - ∑ l, R.lost S j k i (z l) w.1 w.2

end Subthree.Run
