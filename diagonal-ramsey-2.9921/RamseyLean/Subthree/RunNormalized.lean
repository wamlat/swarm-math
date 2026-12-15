import Subthree.PivotScaledColumns

/-! Fourth moments and all entry moments of the normalized graph matrices. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

def normalized (j : Bool) (i : ℕ) (v : R.Row i) (y : R.Col i) :=
  (R.x i).entries j v y / (R.x i).factor j

def linearColumn (j : Bool) (i : ℕ) := column (R.rowWeights i) (R.normalized j i)

lemma normalized_bound (j : Bool) :
    ∀ᶠ i in U, ∀ v y, |R.normalized j i v y| ≤ 2/R.c := by
  filter_upwards [R.matrix_input j] with i hi
  intro v y
  have hs := hi.power.trans_le hi.low
  rw [normalized,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  exact (hi.size _ _).trans (mul_le_mul_of_nonneg_left hi.low
    (div_nonneg (by norm_num) R.hc.le))

theorem normalized_powers (j : Bool) : Powers R.rowWeights (R.columnWeights j) (R.normalized j) :=
  Powers.uniform (R.normalized_bound j) _ _

theorem linear_fourth (j : Bool) : Pivot.Fourth (R.columnWeights j) R.pwr (R.linearColumn j) := by
  let C := Weighted.momentBound (Ent.rate (s.price j) R.δ R.c / (2/R.c)) (2*exp 1) 4
  have hn : Tendsto (fun i => (R.pwr i:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  have ht := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).comp hn).const_div_atTop C
  apply squeeze_zero' (.of_forall fun i => mul_nonneg (sq_nonneg _) (Slots.gram_nonneg _ _ _)) _ ht
  filter_upwards [R.matrix_input j] with i hi
  exact normalized_fourth _ _ _ hi.power hi.low (hi.control.2.tail.avg hi.rate_pos 4)

end Subthree.Run
