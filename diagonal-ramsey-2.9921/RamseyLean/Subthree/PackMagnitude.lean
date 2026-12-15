import Subthree.PackPrefix

/-! Reading a single 128-bit digit of a stored modulus column. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Cache
open Tables

open Tables.Packed

def Column.magnitude (A : Column) (k : ℕ) := (A.cap >>> (128*k)) % radix

lemma sum_lt {f : ℕ → ℕ} {N : ℕ} (h : ∀ i, f i ≤ 30*D) (hn : N < 1600) :
    ∑ i ∈ Finset.range (N+1), f i < radix := by
  have hh := Finset.sum_le_sum (s := Finset.range (N+1)) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at hh
  exact (hh.trans (Nat.mul_le_mul_right _ (show N+1 ≤ 1600 from hn))).trans_lt (by decide)

lemma get {f : ℕ → ℕ} {N k : ℕ} (h : ∀ i, f i ≤ 30*D) (hn : N < 1600) (hk : k ≤ N) :
    (Entry.pack false f N >>> (128*k)) % radix = f k := by
  have he := Packed.extract (fun i => i) k (sum_lt h hn)
  rw [Finset.sum_ite_eq' _ _ _,ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))] at he
  rw [Entry.pack_eq,Packed.encode,Nat.shiftRight_eq_div_pow,pow_mul]
  simpa only [Bool.false_eq_true,↓reduceIte,radix,digit] using he

namespace Exact
variable {G : Grid} {rev : Bool} {a b c data N n k : ℕ} {A : Column}
variable (h : Exact G rev a b c data N A)
include h

lemma mag (hn : N < 1600) (hk : k ≤ N) :
    A.magnitude k = bound (G.transform a b c data k) := by
  rw [h,Column.magnitude]
  exact get (fun i => min_le_left _ _) hn hk

lemma re (hh : G.Known N c data) (hg : G.Valid N) (hb : G.Bounded a b)
    (hm : G.h ≤ 150) (hl : n ≤ N) :
    prefixAt rev N n A.r = Entry.pack rev (fun k => (G.sample rev a b c data k).r) n := by
  rw [h]
  exact prefixAt_pack rev (fun _ hk => (hh.sample_small hb hg hm hk rev).1) hl

lemma im (hh : G.Known N c data) (hg : G.Valid N) (hb : G.Bounded a b)
    (hm : G.h ≤ 150) (hl : n ≤ N) :
    prefixAt rev N n A.i = Entry.pack rev (fun k => (G.sample rev a b c data k).i) n := by
  rw [h]
  exact prefixAt_pack rev (fun _ hk => (hh.sample_small hb hg hm hk rev).2) hl

end Exact

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
