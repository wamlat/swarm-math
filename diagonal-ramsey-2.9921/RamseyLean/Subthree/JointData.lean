import Subthree.PairTest

/-! The endpoint prices of a span and the twelve comparisons attached
to that span. Each side uses the smaller endpoint density. -/
namespace Subthree.Numeric
open Real Poisson Ramsey


structure Limit where
  D : Q
  price : Q
  left : Q
  right : Q

def loadLimit (n : ℕ) : Limit := ⟨readQ n 0,readQ n 1,readQ n 2,readQ n 3⟩

def logCheck (x l : Q) := (1:Q).le (x*l.elo)

def Limit.ok (b : Limit) (w u p q A C : Q) :=
  logCheck b.D b.price && logCheck p b.left && logCheck q b.right &&
    (w*b.price+u*b.left).le A && (w*b.price+u*b.right).le C

structure Joint where
  red : ℕ
  blue : ℕ
  tests : Menu

namespace Joint
variable (z : Joint) (s : Grid.Span)

def left : Site :=
  ⟨fix (min s.lo.p s.hi.p),1/fix s.o.w,(loadLimit z.red).D⟩

def right : Site :=
  ⟨fix (min s.lo.q s.hi.q),fix s.o.u/fix s.o.w,(loadLimit z.blue).D⟩

def ok :=
  (z.left s).p.pos && (z.right s).p.pos &&
  (loadLimit z.red).ok (fix s.o.w) 1 (fix s.lo.p) (fix s.hi.p)
    (fix s.lo.rates.a) (fix s.hi.rates.a) &&
  (loadLimit z.blue).ok (fix s.o.w) (fix s.o.u) (fix s.lo.q) (fix s.hi.q)
    (fix s.lo.rates.c) (fix s.hi.rates.c) &&
  (num 2*(z.left s).μ*readQ z.red 4).le (num 5) &&
  (num 2*(z.right s).μ*readQ z.blue 4).le (num 5) &&
  z.tests.ok (z.left s) (z.right s)

end Joint

def checkJoints : List Grid.Span → List Joint → Bool
  | [],[] => true
  | s :: ss,z :: zs => z.ok s && checkJoints ss zs
  | _,_ => false

def spans (b : Grid.Block) : List Grid.Span :=
  match b.lane with
  | .low _ => []
  | .high _ ss => ss

end Subthree.Numeric
