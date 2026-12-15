import Subthree.PackMagnitude
import Subthree.BoxControl

/-! Retain the certified length with a sample column so that every
later use refers to an available prefix. -/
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

structure Record where
  last : ℕ
  column : Column

namespace Record
variable (U : Record)

structure Valid (G : Grid) (rev : Bool) (a b c data : ℕ) : Prop where
  short : U.last < 1600
  grid : G.Valid U.last
  mesh : G.h ≤ 150
  mass : G.Bounded a b
  known : G.Known U.last c data
  exact : Exact G rev a b c data U.last U.column

def Available (G : Grid) (rev : Bool) (a b c data n : ℕ) :=
  n ≤ U.last ∧ U.Valid G rev a b c data

def realPart (rev : Bool) (n : ℕ) := prefixAt rev U.last n U.column.r
def imagPart (rev : Bool) (n : ℕ) := prefixAt rev U.last n U.column.i

variable {U} {G : Grid} {rev : Bool} {a b c data n k : ℕ}
namespace Available
variable (h : U.Available G rev a b c data n)
include h

lemma re : U.realPart rev n = Entry.pack rev (fun k => (G.sample rev a b c data k).r) n :=
  h.2.exact.re h.2.known h.2.grid h.2.mass h.2.mesh h.1

lemma im : U.imagPart rev n = Entry.pack rev (fun k => (G.sample rev a b c data k).i) n :=
  h.2.exact.im h.2.known h.2.grid h.2.mass h.2.mesh h.1

lemma mag (hk : k ≤ n) :
    U.column.magnitude k = bound (G.transform a b c data k) :=
  h.2.exact.mag h.2.short (hk.trans h.1)

lemma known : G.Known n c data := h.2.known.shrink h.1

end Available
end Record

abbrev Quartet := Bool → Bool → Record

def Shares (V : Quartet) (P : Patch) (G : Grid) (rev : Bool) (n : ℕ) :=
  ∀ i j, (V i j).Available G rev (P.a i) (P.b i) (P.c j) (P.data j) n

def ceilingAt (V : Quartet) (k : ℕ) :=
  Patch.top fun i => Patch.top fun j => (V i j).column.magnitude k

lemma max_dist (a b c d : ℕ) :
    max (min a (b+c)) (min a (b+d)) = min a (b+max c d) := by
  omega

lemma Shares.cap {V : Quartet} {P : Patch} {G : Grid} {rev : Bool} {n : ℕ}
    (h : Shares V P G rev n) (k : ℕ) (hk : k ≤ n) :
    ceilingAt V (G.ref k) = P.cap G k := by
  have he (i j : Bool) := (h i j).mag ((G.ref_le k).trans hk)
  simp only [ceilingAt,Patch.top,he,bound,max_dist,Patch.cap,Patch.normAt]

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
