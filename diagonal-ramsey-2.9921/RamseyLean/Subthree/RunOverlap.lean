import Subthree.EncodeGram

/-! The two overlap operators on the common retained row space. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def ratio (j : Bool) (i : ℕ) := (R.pwr i:ℝ) / (R.x i).factor j

lemma ratio_mem (j : Bool) (i : ℕ) : R.ratio j i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (R.pwr i:ℝ) := (R.x i).npos
  have hs : (R.pwr i:ℝ) ≤ (R.x i).factor j := by
    cases j <;> apply Subthree.Matrix.scale_lower
  have hh := hn.trans_le hs
  exact ⟨(div_pos hn hh).le,(div_le_one hh).mpr hs⟩

theorem scaling (j : Bool) : (R.matrixFactor j).Scaling R.pwr (R.ratio j) := by
  refine ⟨fun i => (R.ratio_mem j i).1,fun i => (R.ratio_mem j i).2,?_⟩
  exact Controlled.of_bound ((R.matrix_input j).mono fun _ hi => encode_factor hi)

def overlap (j : Bool) : RowOp R.Row R.pwr := Multiplier.square (R.scaling j)

theorem overlap_positive (j : Bool) : (R.overlap j).Positive := (R.scaling j).positive

theorem overlap_dominated (j : Bool) : (R.overlap j).Dominated (R.matrixFactor j) :=
  (R.scaling j).dominated

theorem preserves_lists (j : Bool) : Generator.Preserves (R.overlap j) R.listRows :=
  (R.scaling j).preserves (R.list_transport j)

theorem overlap_formula (j : Bool) (i : ℕ) :
    (R.overlap j).T i =
      (R.pwr i:ℝ) • encode (R.rowWeights i) (R.rowWeights i) ((R.x i).X j) := by
  rw [State.X,encode_gram,smul_smul,← div_eq_mul_inv]
  rfl

theorem overlap_rep (j : Bool) (i : ℕ) :
    (R.overlap j).rep.val i =
      encode (R.rowWeights i) (R.rowWeights i) ((R.x i).X j) := by
  change (R.pwr i:ℝ)⁻¹ • (R.overlap j).T i = _
  rw [overlap_formula,inv_smul_smul₀ (by exact (R.x i).npos.ne')]

end Subthree.Run
