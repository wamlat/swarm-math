import Subthree.TableProof

/-! In a polynomial whose nonnegative coefficients sum to less
than the base, a digit recovers the complete coefficient at that
power. The exponents need not be distinct. -/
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

def digit (b k x : ℕ) := (x / b^k) % b

variable {b k : ℕ} {α : Type} {s : Finset α} {f : α → ℕ}

lemma read_digit {x y z : ℕ} (hb : 0 < b) (hx : x < b^k) (hy : y < b) :
    digit b k (x + y*b^k + z*b^(k+1)) = y := by
  rw [digit,pow_succ',← mul_assoc z b,Nat.add_mul_div_right _ _ (by positivity),
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]

lemma low_digit (e : α → ℕ) (k : ℕ) (hf : ∑ i ∈ s, f i < b) :
    (∑ i ∈ s, if e i < k then f i * b^(e i) else 0) < b^k := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hf
  apply (Nat.mul_lt_mul_right hb).mp
  rw [Finset.sum_mul]
  apply lt_of_le_of_lt _ (show (∑ i ∈ s, f i)*b^k < b^k*b by
    rw [mul_comm (b^k) b]
    exact (Nat.mul_lt_mul_right (by positivity)).mpr hf)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h)
  simp

theorem extract (e : α → ℕ) (k : ℕ) (hf : ∑ i ∈ s, f i < b) :
    digit b k (∑ i ∈ s, f i*b^(e i)) = ∑ i ∈ s, if e i = k then f i else 0 := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hf
  let x := fun i => if e i < k then f i*b^(e i) else 0
  let y := fun i => if e i = k then f i else 0
  let z := fun i => if k < e i then f i*b^(e i - (k+1)) else 0
  have he : ∑ i ∈ s, f i*b^(e i) =
      ∑ i ∈ s, x i + (∑ i ∈ s, y i)*b^k + (∑ i ∈ s, z i)*b^(k+1) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) k with h|h|h
    · simp [x,y,z,h,h.ne,h.not_gt]
    · simp [x,y,z,h]
    simp [x,y,z,h,h.ne',h.not_gt,mul_assoc,← pow_add,Nat.sub_add_cancel h]
  have hy : ∑ i ∈ s, y i < b := by
    apply lt_of_le_of_lt _ hf
    apply Finset.sum_le_sum
    intro i _
    unfold y
    split <;> omega
  rw [he]
  exact read_digit hb (low_digit e k hf) hy

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
