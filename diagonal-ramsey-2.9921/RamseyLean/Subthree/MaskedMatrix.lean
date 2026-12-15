import Subthree.CutResponse

/-! Retain an arbitrary set of at most n columns of an operator cut,
then put the result at the projection scale. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}

variable [DecidableEq I]

def selectCols (X : Matrix W I ℝ) (S : Finset I) (a : ℝ) :=
  a⁻¹ • Matrix.of (fun i l => if l ∈ S then X i l else 0)

lemma select_op (h : Op X (a / √s)) (ha : 0 < a) (hs : 0 < s) (S : Finset I) :
    Op (selectCols X S a) (√s)⁻¹ := by
  have ht : |a⁻¹| * (a / √s) = (√s)⁻¹ := by rw [abs_of_pos (by positivity)]; field_simp
  rw [← ht]
  intro J _ Y
  exact Op.smul (Op.masked h (by positivity) S) a⁻¹ Y

omit [Fintype I] in
lemma select_col {S : Finset I} (X : Matrix W I ℝ) (a : ℝ) (l : I) (hl : l ∉ S) :
    ∑ i, selectCols X S a i l ^ 2 = 0 := by
  simp [selectCols,hl]

lemma select_norm (h : Op X (a / √s)) (ha : 0 < a) (hs : 0 < s)
    {S : Finset I} (ht : (S.card:ℝ) ≤ s) : ‖selectCols X S a‖^2 ≤ 1 := by
  have hop : Op (selectCols X S a) (√s)⁻¹ := select_op h ha hs S
  rw [norm_square,sum_comm,← sum_subset (subset_univ S)
    (fun l _ hl => select_col X a l hl)]
  apply (sum_le_sum (s := S) (fun l _ => hop.column_sq l)).trans
  rw [sum_const,nsmul_eq_mul,inv_pow,Real.sq_sqrt hs.le,← div_eq_mul_inv]
  exact (div_le_one hs).mpr ht

end Subthree.Frob
