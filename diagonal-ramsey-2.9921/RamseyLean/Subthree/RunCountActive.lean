import Subthree.RunCountInactive

/-! An empty approximation for the inactive colour gives a jump identically zero at every mark. -/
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

def emptyBatch (R : Run P) : CountBatch R.rowWeights R.pwr where
  A := Empty
  c _ := 0
  term := isEmptyElim

def activeSeries (D : Series R.rowWeights R.pwr) : Series R.rowWeights R.pwr where
  batch m j := if s.u = 0 ∧ j = false then R.emptyBatch else D.batch m j

lemma CountApproximation.active (h : R.CountApproximation E D) :
    R.CountApproximation E (activeSeries D) := by
  intro j
  unfold Series.Approx
  by_cases hj : s.u = 0 ∧ j = false
  · obtain ⟨hu,rfl⟩ := hj
    intro m
    filter_upwards with i
    have hz : (activeSeries D).batch m false = R.emptyBatch := ite_eq_left ⟨hu,rfl⟩
    rw [hz]
    simp [emptyBatch,CountBatch.raw,R.inactive_piece E hu,Weights.mean_const]
    exact (pow_pos (speed_pos m) 3).le
  simp only [activeSeries,ite_eq_right hj]
  exact h j

lemma active_off (D : Series R.rowWeights R.pwr) (h : s.u = 0) (y : Prefix.Space) :
    (activeSeries D).jump false y = 0 := by
  have he (m : ℕ) : (activeSeries D).value m false y = 0 := by
    have hz : (activeSeries D).batch m false = R.emptyBatch := ite_eq_left ⟨h,rfl⟩
    have : IsEmpty ((activeSeries D).batch m false).A := by rw [hz]; exact inferInstanceAs (IsEmpty Empty)
    exact sum_of_isEmpty _
  unfold Series.jump finalValue
  simp_rw [he]
  exact tendsto_const_nhds.limsup_eq

end Subthree.Run
