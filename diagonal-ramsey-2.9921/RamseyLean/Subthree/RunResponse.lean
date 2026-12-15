import Subthree.BothResponses

/-! Every retained graph sequence obeys the same fixed trace constraint in both directions. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Ent.Normal Frob.Tensor

def cap (j : Bool) (A : ℝ) := Signs.jointCost (s.price j) R.δ R.c * A^2

theorem cap_pos (j : Bool) {A : ℝ} (ha : 1 ≤ A) : 0 < R.cap j A := by
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  exact mul_pos (Ent.from_input hi).pos (sq_pos_of_pos (zero_lt_one.trans_le ha))

theorem responses (j : Bool) {A δ : ℝ} (B : ℝ) (ha : 1 ≤ A) (hd : 0 < δ) :
    ∀ᶠ i in U,
      (∀ {I : Type} [Fintype I] [DecidableEq I] {x : R.Row i → Vec I},
        Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
        Near (R.rowWeights i) ((R.x i).entries j) (R.columnWeights j i) x (R.cap j A) δ) ∧
      (∀ {I : Type} [Fintype I] [DecidableEq I] {x : R.Col i → Vec I},
        Quad.Fit (R.columnWeights j i) x (R.pwr i) A B →
        Near (R.columnWeights j i) (Weighted.flip ((R.x i).entries j))
          (R.rowWeights i) x (R.cap j A) δ) := by
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  have ht : Tendsto (fun i => (R.pwr i : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  filter_upwards [R.matrix_input j,ht.eventually (both_responses hi B ha hd)] with i h g
  exact g h

end Subthree.Run
