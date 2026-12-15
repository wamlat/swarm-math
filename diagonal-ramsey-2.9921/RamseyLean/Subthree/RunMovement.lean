import Subthree.CarrySquares

/-! Both orientations of the retained matrix meet the hypotheses for transport of every regular square. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Ent Weighted

theorem to_rows (j : Bool) :
    Quad.Movement R.rowWeights (R.columnWeights j) (fun i => (R.x i).entries j) R.pwr := by
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  constructor
  · refine ⟨Weighted.cost (s.price j) R.δ R.c,1/R.c,_,1+rowBudget (s.price j) R.δ,
      hi.budget,hi.rate_pos,le_add_of_nonneg_right (by unfold rowBudget; positivity),?_⟩
    filter_upwards [R.matrix_input j] with i h
    exact ⟨_,h.power.trans_le h.low,by rw [one_div,inv_mul_eq_div]; exact h.high,
      fun w => (h.control.1.tail w).trans (le_add_of_nonneg_left zero_le_one),h.op⟩
  intro A B ha
  exact ⟨R.cap j A,(R.cap_pos j ha).le,fun t ht =>
    (R.responses j B ha (sq_pos_of_pos ht)).mono fun i h => h.2⟩

theorem to_columns (j : Bool) :
    Quad.Movement (R.columnWeights j) R.rowWeights
      (fun i => Weighted.flip ((R.x i).entries j)) R.pwr := by
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  constructor
  · refine ⟨Weighted.cost (s.price j) R.δ R.c,1/R.c,_,2*exp 1,hi.budget,hi.rate_pos,
      one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp zero_le_one),?_⟩
    filter_upwards [R.matrix_input j] with i h
    exact ⟨_,h.power.trans_le h.low,by rw [one_div,inv_mul_eq_div]; exact h.high,
      h.control.2.tail,h.op.adj h.budget⟩
  intro A B ha
  exact ⟨R.cap j A,(R.cap_pos j ha).le,fun t ht =>
    (R.responses j B ha (sq_pos_of_pos ht)).mono fun i h => h.1⟩

end Subthree.Run
