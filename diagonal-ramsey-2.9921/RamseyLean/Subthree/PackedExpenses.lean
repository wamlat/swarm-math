import Subthree.ReusableColumn

/-! The two columns used to charge the interpolation and rounding
loss can be shared even when different partners need different
frequency cutoffs. -/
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

open Curve

structure Expenses where
  mag : ℕ
  err : ℕ

def magnitude (G : Grid) (rev : Bool) (V : Quartet) (k : ℕ) :=
  Round.result (fixed rev G.h k) (ceilingAt V (G.ref k)) D

def error (G : Grid) (rev : Bool) (V : Quartet) (f : ℕ → ℕ) (k : ℕ) :=
  Round.result (fixed rev G.h k) (ceilingAt V (G.ref k)) (f k)

def costs (G : Grid) (rev : Bool) (V : Quartet) (f : ℕ → ℕ) (n : ℕ) : Expenses :=
  ⟨Entry.pack rev (magnitude G rev V) n,Entry.pack rev (error G rev V f) n⟩

def assemble (G : Grid) (rev : Bool) (V : Quartet) (A : Expenses) (N n : ℕ) :
    Packed.Block where
  re i j := (V i j).realPart rev n
  im i j := (V i j).imagPart rev n
  mag := prefixAt rev N n A.mag
  err := prefixAt rev N n A.err
  lastMag := magnitude G rev V n

lemma pack_congr {u v : ℕ → ℕ} {n : ℕ} (rev : Bool) (he : ∀ i ≤ n, u i = v i) :
    Entry.pack rev u n = Entry.pack rev v n := by
  rw [Entry.pack_eq,Entry.pack_eq,Packed.encode,Packed.encode]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (· * _) (he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

variable {G : Grid} {rev : Bool} {V : Quartet} {n N : ℕ} {B : Box} {L : Logs}
  {X : Cell} {f : ℕ → ℕ}

lemma Shares.mag (h : Shares V (B.patch L) G rev N) (hn : n ≤ N) :
    magnitude G rev V n =
      ((B.patch L).row G rev ((B.patch L).cap G) (B.allowance G L) n).mag := by
  rw [magnitude,h.cap n hn]
  rfl

lemma Shares.err (h : Shares V (B.patch L) G rev N) (hf : ∀ i ≤ N, f i = B.allowance G L i)
    (hn : n ≤ N) : error G rev V f n =
      ((B.patch L).row G rev ((B.patch L).cap G) (B.allowance G L) n).err := by
  rw [error,h.cap n hn,hf n hn]
  rfl

lemma Shares.shrink {P : Patch} (h : Shares V P G rev N) (hn : n ≤ N) :
    Shares V P G rev n := fun i j => ⟨hn.trans (h i j).1,(h i j).2⟩

lemma Shares.costs_eq (h : Shares V (B.patch L) G rev N)
    (hf : ∀ i ≤ N, f i = B.allowance G L i) :
    costs G rev V f N = ⟨(B.block G L rev N).mag,(B.block G L rev N).err⟩ := by
  rw [costs,pack_congr rev (fun _ => h.mag),pack_congr rev (fun _ => h.err hf)]
  rfl

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
