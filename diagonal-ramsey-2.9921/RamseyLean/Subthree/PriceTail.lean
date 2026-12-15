import Subthree.PriceRows

/-! Natural number checks for the normal quantile, density and
each interval of the large rank mesh. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def A : ℕ := 10^12
def M : ℕ := 1024
def total : ℕ := 72*M^2*E

def distance (p : Q) := (2*p.n-p.d) + (p.d-2*p.n)

def lowerEnd (p : Q) (l : ℕ) : Bool :=
  decide (l = 0) ||
    (decide (2*l^2 ≤ E*73) &&
      flux_le 1 (l^2) (high (l^2) 1 36 * p.d) (E*distance p))

def upperEnd (p : Q) (u : ℕ) : Bool :=
  decide (0 < u) && decide (2*u^2 ≤ E*73) &&
    le_flux 1 (u^2) (low (u^2) 1 36 * p.d) (E*distance p)

def height (l y : ℕ) := decide (E^4 ≤ 4*lowerFactor 1 (l^2)*y^2)

def linearPlus (p : Q) (u i : ℕ) :=
  if p.d ≤ 2*p.n then 24*M*A*(i+1)*u else 0
def linearMinus (p : Q) (l i : ℕ) :=
  if p.d ≤ 2*p.n then 0 else 24*M*A*i*l

def edge (u i : ℕ) := if 3*u^2 ≤ 8*E then i else i+1

def major (p : Q) (l u i : ℕ) :=
  let j := edge u i
  total + linearPlus p u i + j^2*(3*u^2) - (linearMinus p l i + j^2*(8*E))

def radius (p : Q) (l u y i : ℕ) :=
  (i+1)*major p l u i*y*p.d / (M*total*p.n) + 1

def testTail (p : Q) (ps : List Point) (l u y i : ℕ) :=
  ps.all fun z => check z (radius p l u y i) ((i+1)^2) (M^2)

def tail (i w : ℕ) :=
  match row i with
  | [] => true
  | z::zs =>
    let l := w % (10^13)
    let u := (w/(10^13)) % (10^13)
    let y := w/(10^26)
    common z.p (z::zs) && lowerEnd z.p l && upperEnd z.p u && height l y &&
      (List.range 128).all (testTail z.p (z::zs) l u y)

end Enclose
end Subthree.Regular
