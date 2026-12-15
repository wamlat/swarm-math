import Subthree.RunFactors

/-! A common notation for the two indicator matrices on retained rows. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

variable (j : Bool)

def block (i : ℕ) (v : R.Row i) (y : R.Col i) :=
  if j then (R.x i).red.H v.val y else (R.x i).blue.H v.val y

def blockMass (i : ℕ) (v : R.Row i) := (R.columnWeights j i).mean (R.block j i v)

def den (i : ℕ) := if j then Matrix.den (R.x i).red else Matrix.den (R.x i).blue
def limitingDen := if j then R.d₁ else R.d₂

theorem den_limit : Tendsto (R.den j) U (𝓝 (R.limitingDen j)) := by
  cases j
  · exact R.right.mono_left Nat.hyperfilter_le_atTop
  · exact R.left.mono_left Nat.hyperfilter_le_atTop

lemma den_bounds (i : ℕ) : R.c ≤ R.den j i ∧ R.den j i ≤ 1 := by
  cases j
  · exact ⟨(R.shifts i).symm.trans_le (R.x i).blue_lower,(R.x i).blue_degree⟩
  · exact ⟨(R.shifts i).symm.trans_le (R.x i).red_lower,(R.x i).red_degree⟩

lemma den_pos (i : ℕ) : 0 < R.den j i := R.hc.trans_le (R.den_bounds j i).1

lemma limitingDen_pos : 0 < R.limitingDen j :=
  R.hc.trans_le (ge_of_tendsto' (R.den_limit j) fun i => (R.den_bounds j i).1)

lemma binary (i : ℕ) (v : R.Row i) (y : R.Col i) :
    R.block j i v y = 0 ∨ R.block j i v y = 1 := by
  cases j
  · exact (R.x i).blue.indicator _ _
  · exact (R.x i).red.indicator _ _

lemma block_range (i : ℕ) (v : R.Row i) (y : R.Col i) :
    0 ≤ R.block j i v y ∧ R.block j i v y ≤ 1 := by
  rcases R.binary j i v y with h|h <;> rw [h] <;> simp

lemma graph_centred (i : ℕ) (v : R.Row i) :
    (R.columnWeights j i).mean ((R.x i).entries j v) = 0 := by
  cases j
  · exact Matrix.centred (R.x i).blue _ _
  · exact Matrix.centred (R.x i).red _ _

end Subthree.Run
