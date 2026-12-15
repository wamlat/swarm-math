import Subthree.LossDualScale

/-! The masks for each graph index are determined by the second list, prior to sampling the two rows. -/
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

abbrev Positions (R : Run P) (A : ℕ → Type) := ∀ i, A i → R.Row i → R.Row i → ℝ

def highSets (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k i : ℕ) :=
  highColumns (R.rowWeights i) ((R.x i).entries j) (S.f i) (Ultra.allowance k)

def lost (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k : ℕ) : R.Positions A :=
  R.positionScore j (R.highSets S j k)

def rest (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k : ℕ) : R.Positions A :=
  fun i l w v => R.overlapScore j i w v - R.lost S j k i l w v

def highCap (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k : ℕ) :=
  Weighted.cost (s.price j) R.δ R.c * S.C / Ultra.allowance k ^ 2

lemma high_cap (g : S.μ = R.rowWeights) (j : Bool) (k : ℕ) :
    0 ≤ R.highCap S j k ∧ ∀ᶠ i in U, ∀ l,
      ES.mass (R.columnWeights j i) (R.highSets S j k i l) * R.pwr i ≤ R.highCap S j k := by
  have hf : ∀ᶠ i in U, ∀ l, ES.mass (R.columnWeights j i)
      (R.highSets S j k i l) * R.pwr i ≤ R.highCap S j k := by
    filter_upwards [R.matrix_input j,S.valid] with i hi hs
    rw [g] at hs
    exact (transfer_input hi).high_mass hs (Ultra.allowance_pos k)
  obtain ⟨_,hi⟩ := (R.matrix_input j).exists
  have hp := hi.budget
  have hc := S.valid.exists.choose_spec.constant
  exact ⟨div_nonneg (mul_nonneg hp.le hc.le) (sq_nonneg _),hf⟩

end Subthree.Run
