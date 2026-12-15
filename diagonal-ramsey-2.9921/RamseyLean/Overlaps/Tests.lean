module

public import Overlaps.Charges
public import Overlaps.Bounds

/-! Exact Boolean verifier for the complete list of degree intervals. -/

@[expose] public section
namespace Overlaps.Cert
open Bounds

def ordinate (j : ℕ) := if j = 0 ∨ j = 400 then 10050336854 else level j

def indices := 0 :: 400 :: List.range' 4 393

structure Design where
  mode : Mode
  w : ℕ
  u : ℕ
  r : ℕ

def Design.ok (o : Design) := o.mode.valid o.u && decide (0 < o.w ∧ 0 < o.r ∧ o.r < S)

structure Rates where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

structure Row where
  p : ℕ
  q : ℕ
  jp : JBound
  jq : JBound
  fr : Fee
  fb : Fee
  rates : Rates

def Row.basic (z : Row) (o : Design) (d : ℕ) :=
  decide (0 < z.p ∧ z.p < d ∧ d < S ∧ 0 < z.q ∧ z.q + d < S) &&
  z.jp.ok z.p o.mode.tilt && z.jq.ok z.q o.mode.tilt &&
  z.fr.ok o.mode.left o.r o.mode.extra &&
  z.fb.ok o.mode.right (S-o.r) o.mode.extra &&
  decide (z.jp.full*S + o.u*z.jq.part + o.w*z.fr.cap < z.rates.a*S ∧
    z.jp.part*S + o.u*z.jq.full + o.w*z.fb.cap < z.rates.c*S)

def Rates.supports (z : Rates) (u j : ℕ) :=
  decide (400 * ordinate j ≤ j*z.a + (400-j)*z.b ∧
          u*400*ordinate j ≤ S*(j*z.c + (400-j)*z.e))

def Rates.gap (z : Rates) (o : Design) (j : ℕ) :=
  decide (S*((400-j)*(z.a+z.e) + j*(z.b+z.c)) < 400*(S+o.w+o.u)*ordinate j)

def Row.ok (z : Row) (o : Design) (d i : ℕ) :=
  z.basic o d && z.rates.gap o i && z.rates.gap o (i+1) && indices.all (z.rates.supports o.u)

structure Outer where
  d : ℕ
  o : Design
  z : Row

def Outer.ok (a : Outer) (i : ℕ) :=
  a.o.ok && decide (a.o.u = 0) && a.z.ok a.o a.d i

structure Span where
  stop : ℕ
  o : Design
  lo : Row
  hi : Row

def segments (i last : ℕ) : ℕ → List Span → Bool
  | a, [] => decide (a = last)
  | a, s :: ss => decide (a < s.stop) && s.o.ok && s.lo.ok s.o a i &&
      s.hi.ok s.o s.stop i && segments i last s.stop ss

inductive Lane where
  | low (cap : ℕ)
  | high (blue : Outer) (spans : List Span)

structure Block where
  i : ℕ
  red : Outer
  lane : Lane

def Block.ok (b : Block) :=
  decide (4 ≤ b.i ∧ b.i < 200) && b.red.ok b.i &&
  match b.lane with
  | .low cap => upper S (S-b.red.d) cap &&
    decide (cap + (400-b.i)*ordinate b.i < ordinate b.i + (400-b.i)*ordinate (b.i+1))
  | .high a spans => a.ok (399-b.i) && segments b.i b.red.d (S-a.d) spans

end Overlaps.Cert
