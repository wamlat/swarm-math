import Subthree.BoxCut

/-! A leaf of a checked subdivision uses a common cutoff and
requires equality with the two current integer boxes. -/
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

def same (B C : Box) :=
  B.a == C.a && B.b == C.b && B.a' == C.a' && B.b' == C.b' &&
    B.c == C.c && B.d == C.d && B.fixed == C.fixed

lemma same_eq {B C : Box} (h : same B C = true) : B = C := by
  cases B
  cases C
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  simp_all

structure Card (G : Grid) (rev : Bool) where
  side : Side
  sound : side.Sound G rev

variable {G H : Grid} {p : Form} {s N n m : ℕ} {B C : Box} {X Y : Cell}

def leaf (s N m : ℕ) (B C : Box) (n : ℕ) (a : Card G false) (b : Card H true) :=
  decide (0 < n ∧ n ≤ N ∧ n ≤ a.side.last ∧ n ≤ b.side.last) &&
    same B a.side.box && same C b.side.box &&
    Packed.check s n m (a.side.block G false n) (b.side.block H true n)

theorem leaf_ok (hg : G.Matches p s false) (hh : H.Matches p s true)
    (hx : B.Matches X) (hy : C.Matches Y) {a : Card G false} {b : Card H true}
    (h : leaf s N m B C n a b = true) : Packed.Cover p s N m X Y := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hl,ha,hb⟩,he⟩,hf⟩,ht⟩ := h
  rw [same_eq he] at hx
  rw [same_eq hf] at hy
  exact .leaf ⟨n,_,_,hn,hl,a.sound hx hg ha,b.sound hy hh hb,ht⟩

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
