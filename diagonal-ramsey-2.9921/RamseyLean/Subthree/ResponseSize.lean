import Subthree.LinearMoments

/-! Bounds for the total squared response at each individual column
and for the mean squared response of each individual label. -/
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

omit [Fintype V] in
lemma vector_size (μ : Weights W) (hl : ∀ i y, |R i y| ≤ d*s) (y : V) :
    ∑ i, (√(μ.mass i)*R i y)^2 ≤ (d*s)^2 := by
  simp only [mul_pow (√_),Real.sq_sqrt (μ.nonneg _)]
  exact μ.mean_le (f := fun i => R i y ^ 2)
    (fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hl i y) _)

omit [Fintype V] in
lemma response_size (hl : ∀ i y, |R i y| ≤ d*s) (hop : Op X (a/√s))
    (ha : 0 ≤ a) (hs : 0 < s) (y : V) :
    ∑ l, response μ R X y l ^ 2 ≤ (a*d)^2*s := by
  simp only [response,neg_sq]
  apply (hop.row_sq (by positivity) (fun i => √(μ.mass i)*R i y)).trans
  apply (mul_le_mul_of_nonneg_left (vector_size μ hl y) (sq_nonneg _)).trans_eq
  rw [div_pow,Real.sq_sqrt hs.le]
  field_simp

lemma response_second (hl : Weighted.Op ν μ (Weighted.flip R) b) (hb : 0 ≤ b)
    (hop : Op X (a/√s)) (hs : 0 < s) (l : I) :
    ν.mean (fun y => response μ R X y l ^ 2) ≤ b*a^2/s := by
  have he := hl (fun i => functions μ X i l)
  have eq (y : V) :
      response μ R X y l ^ 2 =
        Ent.action μ (Weighted.flip R) (fun i => functions μ X i l) y ^ 2 := by
    rw [← neg_sq,← response_image]
    rfl
  simp only [eq]
  apply he.trans
  rw [mul_div_assoc,← Real.sq_sqrt hs.le,← div_pow]
  exact mul_le_mul_of_nonneg_left
    ((unweight_sq μ (fun i => X i l)).trans (hop.column_sq l)) hb

end Subthree.Frob
