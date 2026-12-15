import Subthree.PatchCap

/-! A single column, shared between any rectangles with the same
vertex. The two sample coordinates are oriented for multiplication.
The modulus column always starts at the least significant digit. -/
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

structure Column where
  r : ℕ
  i : ℕ
  cap : ℕ

def bound (p : Point) := min (30*D) (4000000000000000000 + Root.modulus p)

def build (G : Grid) (rev : Bool) (a b c data n : ℕ) : Column :=
  ⟨Entry.pack rev (fun k => (G.sample rev a b c data k).r) n,
   Entry.pack rev (fun k => (G.sample rev a b c data k).i) n,
   Entry.pack false (fun k => bound (G.transform a b c data k)) n⟩

def check (G : Grid) (rev : Bool) (a b c data n : ℕ) (A : Column) : Bool :=
  let B := build G rev a b c data n
  A.r == B.r && A.i == B.i && A.cap == B.cap

def Exact (G : Grid) (rev : Bool) (a b c data n : ℕ) (A : Column) :=
  A = build G rev a b c data n

lemma equal {A B : Column} (hr : A.r = B.r) (hi : A.i = B.i) (hc : A.cap = B.cap) :
    A = B := by
  cases A
  cases B
  simp_all

theorem exact_of_check {G : Grid} {rev : Bool} {a b c data n : ℕ} {A : Column}
    (h : check G rev a b c data n A = true) : Exact G rev a b c data n A := by
  rw [check] at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact equal h.1.1 h.1.2 h.2

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
