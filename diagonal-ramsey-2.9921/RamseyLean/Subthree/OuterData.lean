import Subthree.OneChoice

/-! Each outer plan has one active column. Both the tangent and
Fourier alternatives use the same branch verifier. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal Poisson Grid

structure OuterData where
  method : Choice
  rd : ℕ
  bl : ℕ
  cut : ℕ
  side : ℕ

namespace OuterData
variable (w : OuterData) (o : Grid.Outer)

def site : Site := ⟨fix o.z.p,1/fix o.o.w,(loadLimit w.rd).D⟩
def alt := loadSide w.method.t w.method.t w.side
def solo : Solo := ⟨(loadLimit w.rd).D,w.alt,loadCut w.cut,readQ w.cut 4⟩
def market : Market :=
  ⟨w.method.weight*(loadLimit w.bl).D,(w.site o).p,(w.site o).μ,w.alt.K⟩

def ok :=
  decide (o.o.u = 0) && w.method.t.pos && w.method.t.lt 1 &&
  logCheck (loadLimit w.rd).D (loadLimit w.rd).price &&
  logCheck (fix o.z.p) (loadLimit w.rd).left &&
  (fix o.o.w*((loadLimit w.rd).price+w.method.base)+(loadLimit w.rd).left).le (fix o.z.rates.a) &&
  logCheck (loadLimit w.bl).D (loadLimit w.bl).price &&
  (fix o.o.w*(loadLimit w.bl).price).le (fix o.z.rates.c) &&
  w.solo.ok (w.market o) &&
  w.method.check (w.site o).μ w.alt.K w.solo.sum

def needs (F : Cost) := Request F (w.site o).p w.method.t w.alt.K

end OuterData

structure Exhibit where
  first : OuterData
  other : Option OuterData
  inner : List Joint

namespace Exhibit
variable (e : Exhibit) (b : Grid.Block)

def ok := e.first.ok b.red && checkJoints (spans b) e.inner &&
  match b.lane,e.other with
  | .low _,none => true
  | .high a _,some w => w.ok a
  | _,_ => false

end Exhibit
end Subthree.Numeric
