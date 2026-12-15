import Subthree.PackedSum

/-! Exact scaling formulas for signed and unsigned dot products. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

namespace Packed

variable {n : ℕ} {f g : ℕ → ℕ}

lemma unsigned_dot (hf : Small n f) (hg : Small n g) (hn : n < 1600) :
    (∑ i ∈ Finset.range (n+1), above (f i)*above (g i)) =
      (scalar n (encode false n f) (encode true n g):ℝ) / (den:ℝ)^2 := by
  rw [scalar_eq hf hg hn,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [above,above,Nat.cast_mul]
  ring

lemma centered_dot (n : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range (n+1), ((f i:ℝ)-bias)*((g i:ℝ)-bias)) =
      (∑ i ∈ Finset.range (n+1), (f i:ℝ)*g i) + ((n:ℝ)+1)*(bias:ℝ)^2 -
        (bias:ℝ)*((∑ i ∈ Finset.range (n+1), (f i:ℝ))+(∑ i ∈ Finset.range (n+1), (g i:ℝ))) := by
  have he : ((n:ℝ)+1)*(bias:ℝ)^2 = ∑ _i ∈ Finset.range (n+1), (bias:ℝ)^2 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  rw [he,mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma signed_dot (hf : Small n f) (hg : Small n g) (hn : n < 1600) :
    (∑ i ∈ Finset.range (n+1), signed (f i)*signed (g i)) =
      ((profit n (encode false n f) (encode true n g):ℝ) -
        charge (encode false n f) (encode true n g)) / (den:ℝ)^2 := by
  rw [profit,charge,scalar_eq hf hg hn,tally_eq hf hn,tally_eq hg hn]
  push_cast
  rw [← centered_dot,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [signed,signed]
  ring

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
