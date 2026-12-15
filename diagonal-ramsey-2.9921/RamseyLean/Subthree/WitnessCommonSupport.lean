import Subthree.WitnessNetAction

/-! Positive row weight forces every sampled edge. The chosen active column is supported on the common neighborhood. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma column_miss (i : ℕ) (x : Outcome R i) (h : 0 < R.exponentR d.j i)
    (y : R.Col i) (r : Round R i)
    (hy : ¬ (R.x i).C.Adj d.j y (R.vertices i (pick x) r)) :
    d.column i d.j x y = 0 := by
  unfold column
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ r)
  simp [H,columnFactor,bias,mixing,restricted,block_active h (pick x r) y hy]

lemma row_survives {x : Outcome R i} {u : R.Row i} (hw : d.W i x u ≠ 0) :
    R.remaining d.j i (pick x) u = 1 := by
  unfold remaining survives
  apply ite_eq_left
  intro r
  have he : (R.rowColour i).Adj d.j u (pick x r) := by
    by_contra hh
    apply hw
    unfold W
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ r)
    rw [w,K,maskedPivot,ite_eq_right hh,mul_zero]
  exact ⟨fun h => he.1 (Subtype.ext h),he.2⟩

lemma near_Z {x : Outcome R i} (hk : 2 ≤ (rounds (R.pwr i):ℝ))
    (hx : d.Near i x) (l : Bool) : d.Z i l x ∈ Set.Icc (1/2:ℝ) 2 :=
  Growth.near_range hk (hx l)

lemma near_pos {x : Outcome R i} (hk : 2 ≤ (rounds (R.pwr i):ℝ))
    (hx : d.Near i x) (l : Bool) : 0 < d.Z i l x :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (d.near_Z hk hx l).1


end DeletionWitness

end Subthree.Run
