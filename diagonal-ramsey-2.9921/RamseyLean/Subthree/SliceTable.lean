import Subthree.AssembleBlock

/-! A set of four integer bounds at each frequency can be used for
all masses on the same scale interval. The value of the rotation
does not enter these bounds. -/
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

structure Estimates where
  plain : ℕ
  shift : ℕ
  slope : ℕ
  second : ℕ

def extractAt (x k : ℕ) := (x >>> (160*k)) % 2^160

def Estimates.read (U : Estimates) (k : ℕ) : Estimates :=
  ⟨extractAt U.plain k,extractAt U.shift k,extractAt U.slope k,extractAt U.second k⟩

def compute (I : Slice) (G : Grid) (data k : ℕ) : Estimates :=
  let f := frequency G.s G.h k
  let p := G.term I.m data k
  ⟨I.b0 f p,I.shift f p,I.b1 f p,I.b2 f p⟩

def compare (x y : Estimates) : Bool :=
  x.plain == y.plain && x.shift == y.shift && x.slope == y.slope && x.second == y.second

def verify (I : Slice) (G : Grid) (data N : ℕ) (U : Estimates) : Bool :=
  (List.range (N+1)).all fun k => compare (U.read k) (compute I G data k)

def Agrees (I : Slice) (G : Grid) (data N : ℕ) (U : Estimates) :=
  ∀ k ≤ N, U.read k = compute I G data k

def expenseAt (B : Box) (U : Estimates) (k : ℕ) :=
  let t := U.read k
  min (2*D) (expense (delta B.b' B.b) (if B.fixed then t.shift else t.plain)
    (delta B.d B.c) (max B.b B.b') t.slope t.second)

variable {G H : Grid} {N n : ℕ} {I : Slice} {U : Estimates} {data : ℕ}

lemma compare_ok {x y : Estimates} (h : compare x y = true) : x = y := by
  cases x
  cases y
  simp only [compare,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  simp_all

theorem verified (h : verify I G data N U = true) : Agrees I G data N U := by
  intro k hk
  exact compare_ok (List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma Agrees.shrink (h : Agrees I G data N U) (hl : n ≤ N) : Agrees I G data n U :=
  fun k hk => h k (hk.trans hl)

lemma Agrees.at_grid (h : Agrees I G data N U) (hs : H.s = G.s) (hh : H.h = G.h) :
    Agrees I H data N U := by
  intro k hk
  rw [h k hk]
  simp only [compute,Grid.term,Grid.coordinate,hs,hh]

lemma Agrees.fee {B : Box} {L : Logs} (h : Agrees B.slice G L.m N U) :
    ∀ k ≤ N, expenseAt B U k = B.allowance G L k := by
  intro k hk
  rw [expenseAt,h k hk]
  rfl

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
