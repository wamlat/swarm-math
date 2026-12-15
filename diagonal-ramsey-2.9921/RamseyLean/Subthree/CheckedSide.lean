import Subthree.ColumnInputs

/-! All certificates belonging to one side of a rectangle pair.
The grid and the orientation are parameters so the same certificate
can be used for any compatible partner. -/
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

structure Side where
  box : Box
  last : ℕ
  records : Quartet
  fees : Expenses

namespace Side
variable (S : Side) (G : Grid) (rev : Bool)

def block (n : ℕ) := assemble G rev S.records S.fees S.last n

def Sound : Prop := ∀ {X : Cell} {p : Form} {s n : ℕ}, S.box.Matches X →
  G.Matches p s rev → n ≤ S.last → Packed.Ready p s n rev X (S.block G rev n)

def check (U : Estimates) :=
  let A := costs G rev S.records (expenseAt S.box U) S.last
  S.fees.mag == A.mag && S.fees.err == A.err

lemma fees_eq {A B : Expenses} (h : A.mag == B.mag && A.err == B.err) : A = B := by
  cases A
  cases B
  simp_all

variable {S G rev} {L : Logs} {H : Grid} {N : ℕ} {U : Estimates}

theorem sound (hv : Shares S.records (S.box.patch L) G rev S.last)
    (he : S.box.c+S.box.d = 2*S.box.slice.m)
    (hm : G.Known S.last S.box.slice.m L.m)
    (hu : Agrees S.box.slice H L.m N U)
    (hg : G.s = H.s ∧ G.h = H.h ∧ S.last ≤ N)
    (ht : S.check G rev U = true) : S.Sound G rev := by
  intro X p s n hx hp hn
  have hs := (hu.at_grid hg.1 hg.2.1).shrink hg.2.2
  have hc : S.fees = costs G rev S.records (expenseAt S.box U) S.last :=
    fees_eq ht
  exact hv.ready (hv.certified he hm) hx hn hc hs.fee hp

end Side

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
