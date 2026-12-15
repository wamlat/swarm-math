import Subthree.PackedDigit

/-! Packing opposite orientations of two vectors into base
2^128. The digit at the middle position of their product is the
dot product. Each number in a vector has at most 48 bits. -/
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

def radix : ℕ := 2^128
def limit : ℕ := 2^48
def Small (n : ℕ) (f : ℕ → ℕ) := ∀ i ≤ n, f i < limit
def encode (rev : Bool) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), f i * radix^(if rev then n-i else i)

def scalar (n x y : ℕ) := digit radix n (x*y)

variable {n : ℕ} {f g : ℕ → ℕ}

lemma Small.sum (h : Small n f) (hn : n < 1600) :
    ∑ i ∈ Finset.range (n+1), f i ≤ 1600*limit := by
  apply le_trans _ (Nat.mul_le_mul_right limit (show n+1 ≤ 1600 from hn))
  have he := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i hi =>
    (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).le)
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using he

lemma mass_bound (hf : Small n f) (hg : Small n g) (hn : n < 1600) :
    ∑ a ∈ Finset.range (n+1) ×ˢ Finset.range (n+1), f a.1 * g a.2 < radix := by
  rw [Finset.sum_product,← Finset.sum_mul_sum]
  exact lt_of_le_of_lt (Nat.mul_le_mul (hf.sum hn) (hg.sum hn)) (by decide)

lemma product (f g : ℕ → ℕ) (n : ℕ) :
    encode false n f * encode true n g =
      ∑ a ∈ Finset.range (n+1) ×ˢ Finset.range (n+1),
        (f a.1*g a.2)*radix^(a.1+(n-a.2)) := by
  rw [encode,encode,Finset.sum_mul_sum,Finset.sum_product]
  simp only [Bool.false_eq_true,↓reduceIte,pow_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scalar_eq (hf : Small n f) (hg : Small n g) (hn : n < 1600) :
    scalar n (encode false n f) (encode true n g) =
      ∑ i ∈ Finset.range (n+1), f i*g i := by
  rw [scalar,product,extract (fun a : ℕ × ℕ => a.1+(n-a.2)) n (mass_bound hf hg hn),
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply (Finset.sum_congr (g := fun j => if i = j then f i*g j else 0) rfl _).trans
  · rw [Finset.sum_ite_eq,ite_eq_left hi]
  intro j hj
  have h := Finset.mem_range.mp hj
  simp only [show i+(n-j) = n ↔ i = j by omega]

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
