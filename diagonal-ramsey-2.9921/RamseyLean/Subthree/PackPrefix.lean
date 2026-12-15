import Subthree.VertexColumn

/-! A column certified to one cutoff is usable at every smaller
cutoff. Division removes low digits in reversed columns, and
remainder removes high digits in ordinary columns. -/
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

def prefixAt (rev : Bool) (N n x : ℕ) :=
  if rev then x / radix^(N-n) else x % radix^(n+1)

variable {f : ℕ → ℕ} {N n : ℕ}

lemma pack_lt (h : Packed.Small n f) :
    Entry.pack false f n < radix^(n+1) := by
  induction n with
  | zero =>
    rw [Entry.pack,pow_one]
    exact (h 0 le_rfl).trans (by decide)
  | succ n ih =>
    have hi := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have hh : f (n+1) + 1 ≤ radix := (h (n+1) le_rfl).trans (by decide)
    rw [Entry.pack,ite_eq_right Bool.false_ne_true,pow_succ' radix (n+1)]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hh)
    rw [Nat.add_mul,one_mul,add_comm _ (radix^(n+1))]
    exact Nat.add_lt_add_right hi _

lemma drop_first (h : Packed.Small (N+1) f) :
    Entry.pack true f (N+1) / radix = Entry.pack true f N := by
  rw [Entry.pack,ite_eq_left rfl,add_comm,Nat.add_mul_div_right _ _ (by decide : 0 < radix),
    Nat.div_eq_of_lt ((h (N+1) le_rfl).trans (by decide : limit < radix)),zero_add]

lemma drop_last (f : ℕ → ℕ) (hl : n ≤ N) :
    Entry.pack false f (N+1) % radix^(n+1) = Entry.pack false f N % radix^(n+1) := by
  rw [Entry.pack,ite_eq_right Bool.false_ne_true]
  have he : radix^(N+1) = radix^(N-n)*radix^(n+1) := by
    rw [← pow_add,show N-n+(n+1) = N+1 by omega]
  rw [he,← mul_assoc,Nat.add_mul_mod_self_right]

lemma prefix_low (h : Packed.Small N f) (hl : n ≤ N) :
    Entry.pack false f N % radix^(n+1) = Entry.pack false f n := by
  induction N,hl using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (pack_lt h)
  | succ N hl ih =>
    rw [drop_last f hl]
    exact ih (fun i hi => h i (Nat.le_succ_of_le hi))

lemma prefix_high (h : Packed.Small N f) (hl : n ≤ N) :
    Entry.pack true f N / radix^(N-n) = Entry.pack true f n := by
  induction N,hl using Nat.le_induction with
  | base => rw [Nat.sub_self,pow_zero,Nat.div_one]
  | succ N hl ih =>
    have he : N+1-n = N-n+1 := by omega
    rw [he,pow_succ' radix (N-n),← Nat.div_div_eq_div_mul,drop_first h]
    exact ih (fun i hi => h i (Nat.le_succ_of_le hi))

lemma prefixAt_pack (rev : Bool) (h : Packed.Small N f) (hl : n ≤ N) :
    prefixAt rev N n (Entry.pack rev f N) = Entry.pack rev f n := by
  cases rev
  · rw [prefixAt,ite_eq_right Bool.false_ne_true]
    exact prefix_low h hl
  rw [prefixAt,ite_eq_left rfl]
  exact prefix_high h hl

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
