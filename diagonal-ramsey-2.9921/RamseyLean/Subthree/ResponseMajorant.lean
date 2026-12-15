import Subthree.ResponseSize

/-! Nonnegative arrays dominated by a fixed multiple of the squared
responses inherit all three bounds. -/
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
variable {B : ℝ} {g : V → I → ℝ}

lemma mean_majorant (hl : Weighted.Op ν μ (Weighted.flip R) B) (hb : 0 ≤ B)
    (hop : Op X (a/√s)) (hs : 0 < s) (hc : 0 ≤ c)
    (hg : ∀ y l, g y l ≤ c * response μ R X y l ^ 2)
    (l : I) :
    ν.mean (fun y => g y l) ≤ c*(B*a^2)/s := by
  apply (ν.mean_mono (fun y => hg y l)).trans
  rw [Weights.mean_scale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (response_second hl hb hop hs l) hc

omit [Fintype V] in
lemma length_majorant (hl : ∀ i y, |R i y| ≤ d*s) (hop : Op X (a/√s))
    (ha : 0 ≤ a) (hs : 0 < s) (hc : 0 ≤ c)
    (hg : ∀ y l, g y l ≤ c * response μ R X y l ^ 2) (y : V) :
    ∑ l, g y l ≤ c*(a*d)^2*s := by
  apply (sum_le_sum (s := univ) (fun l _ => hg y l)).trans
  rw [← mul_sum,mul_assoc c]
  exact mul_le_mul_of_nonneg_left (response_size hl hop ha hs y) hc

lemma exp_majorant (h : Bounds ν μ (Weighted.flip R) s b d) (hs : 0 < s)
    (ha : 0 < a) (hop : Op X (a/√s)) (hc : 0 < c)
    (hg : ∀ y l, g y l ≤ c * response μ R X y l ^ 2)
    (S : Finset I) (ht : (S.card:ℝ) ≤ s) :
    ν.mean (fun y => exp (exponent d/a^2/c * partialSum g S y)) ≤ exp 1 := by
  classical
  apply le_trans _ (select_exp h hs ha hop ht)
  apply ν.mean_mono
  intro y
  rw [Real.exp_le_exp,div_mul_eq_mul_div,mul_div_assoc]
  have hd := exponent_pos h.pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀' hc,mul_sum]
  exact sum_le_sum fun l _ => hg y l

end Subthree.Frob
