import Subthree.RunThreeTotals

/-! Continuity in the score and a common majorant for the three reported totals. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}

lemma Reading.bound (hf : 1 ≤ F) (j c : Bool) (z : Reading) (x : ℝ) :
    |z.eval j F c x| ≤ F * (1 + |x|) := by
  have hp := zero_lt_one.trans_le hf
  rw [mul_add,mul_one]
  cases z with
  | hit =>
    rw [eval,abs_of_nonneg]
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
    apply le_min hp.le
    unfold Ramsey.payoff
    split <;> positivity
  | mass =>
    rw [eval,abs_one]
    exact hf.trans (le_add_of_nonneg_right (by positivity))
  | linear =>
    rw [eval,abs_mul,abs_of_pos hp]
    exact le_add_of_nonneg_left hp.le

lemma Reading.cont (j c : Bool) (F : ℝ) (z : Reading) :
    Continuous (fun x => z.eval j F c x) := by
  cases z with
  | hit =>
    by_cases h : j = c
    · simp only [eval,Ramsey.payoff,h,or_true,↓reduceIte]
      exact continuous_const.min continuous_exp
    simp [eval,Ramsey.payoff,h,continuous_const]
  | mass => exact continuous_const
  | linear => exact continuous_const.mul continuous_id

lemma Reading.meas {Ω : Type} [MeasurableSpace Ω] {u : Ω → Bool} {v : Ω → ℝ}
    (j : Bool) (F : ℝ) (z : Reading) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω => z.eval j F (u ω) (v ω)) :=
  Prefix.measurable_by_cases (i := u) (f := fun c ω => z.eval j F c (v ω))
    (fun _ => hu (measurableSet_singleton _)) (fun c => (z.cont j c F).measurable.comp hv)

end Subthree.Run
