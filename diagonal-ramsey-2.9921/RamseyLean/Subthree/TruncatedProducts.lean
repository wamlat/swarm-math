import Subthree.CutGenerator

/-! Products of truncated generators approximate the original
products in normalized trace norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma factor_difference (A X : Matrix I J ℝ) (B Y : Matrix K J ℝ) :
    nuclear (X*Yᵀ - A*Bᵀ) ≤ ‖X-A‖*‖Y‖ + ‖A‖*‖Y-B‖ := by
  have he : X*Yᵀ - A*Bᵀ = (X-A)*Yᵀ + A*(Y-B)ᵀ := by
    rw [Matrix.sub_mul,Matrix.transpose_sub,Matrix.mul_sub]; abel
  rw [he]
  exact (nuclear_add _ _).trans (add_le_add (factor_nuclear _ _) (factor_nuclear _ _))

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator

variable (A : Generator I J n) (B : Generator K J n)

def pair : Seq (Mats I K) := Ultra.Seq.mk _ (controlled_product A.controlled B.controlled)

def paired (m : ℕ) := (A.trunc m).pair (B.trunc m)

lemma pair_bound : ‖image (A.pair B)‖ ≤ √(A.C*B.C) := by
  apply le_of_tendsto (image_norm _)
  filter_upwards [A.fourth,B.fourth] with i hi hj
  apply Real.le_sqrt_of_sq_le
  exact (cross_bound _ _).trans (mul_le_mul hi hj (norm_nonneg _) A.nn)

lemma product_trace (hn : Tendsto n U atTop) : TraceApprox n (A.paired B) (A.pair B) := by
  have ht := allowance_limit.mul_const (2*A.C*B.C)
  rw [zero_mul] at ht
  refine ⟨_,ht,fun m => ?_⟩
  filter_upwards [A.tail hn m,B.tail hn m,A.second,(B.trunc m).second,
    hn.eventually (eventually_gt_atTop (0:ℕ))] with i ha hb hx hy hi
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ hp).mpr
  apply (factor_difference (A.T i) ((A.trunc m).T i) (B.T i) ((B.trunc m).T i)).trans
  apply (add_le_add (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx))).trans_eq
  change allowance m * (A.C * √(n i:ℝ)) * (B.C * √(n i:ℝ)) +
    A.C * √(n i:ℝ) * (allowance m * (B.C * √(n i:ℝ))) = _
  calc
    _ = allowance m * (2*A.C*B.C) * (√(n i:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le]

end Generator
end Subthree.Frob
