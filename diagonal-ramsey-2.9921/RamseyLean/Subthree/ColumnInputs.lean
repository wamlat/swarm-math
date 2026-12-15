import Subthree.SliceTable

/-! Small numerical conditions linking the log tables, the integer
grid and a possibly shorter column. -/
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

lemma known_zero (G : Grid) (n data : ℕ) : G.Known n 0 data :=
  ⟨Nat.zero_le _, Or.inl rfl⟩

lemma known {G : Grid} {c data n N : ℕ} (h : Series.Accurate G.s G.h c N data)
    (hh : c ≤ D ∧ n ≤ N) : G.Known n c data :=
  ⟨hh.1,Or.inr fun k hk => h k (hk.trans hh.2)⟩

def gridTest (G : Grid) (a b N : ℕ) :=
  decide (N < 1600 ∧ G.s ≤ 750 ∧ G.h*N ≤ 232000 ∧ G.up ≤ 1000 ∧ G.down ≤ 1000 ∧
    G.h ≤ 150 ∧ a+b ≤ 5*D ∧ (G.s ≤ 400 ∨ a+b ≤ D))

theorem record {G : Grid} {rev : Bool} {a b c data N : ℕ} {A : Column}
    (h : Exact G rev a b c data N A) (hk : G.Known N c data)
    (ht : gridTest G a b N = true) : (Record.mk N A).Valid G rev a b c data := by
  obtain ⟨hn,hs,hf,hu,hd,hg,hm⟩ := of_decide_eq_true ht
  exact ⟨hn,⟨hs,hf,hu,hd⟩,hg,hm,hk,h⟩

def four (a b c d : Record) : Quartet :=
  fun i j => if i then (if j then d else c) else (if j then b else a)

def lengths (N : ℕ) (a b c d : Record) :=
  decide (N ≤ a.last ∧ N ≤ b.last ∧ N ≤ c.last ∧ N ≤ d.last)

theorem share {G : Grid} {rev : Bool} {B : Box} {L : Logs} {N : ℕ} {a b c d : Record}
    (ha : a.Valid G rev B.a B.b B.c L.l) (hb : b.Valid G rev B.a B.b B.d L.r)
    (hc : c.Valid G rev B.a' B.b' B.c L.l) (hd : d.Valid G rev B.a' B.b' B.d L.r)
    (hn : lengths N a b c d = true) :
    Shares (four a b c d) (B.patch L) G rev N := by
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hn
  rintro (_|_) (_|_)
  · exact ⟨h1,ha⟩
  · exact ⟨h2,hb⟩
  · exact ⟨h3,hc⟩
  exact ⟨h4,hd⟩

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
