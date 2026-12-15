import Subthree.Charge
import Subthree.Exhibit

/-! Reuse the same bound at a grid point for every less expensive
request. Each occupied slot in a row contains the coefficient of
the quadratic bound, in units of 10⁻⁸. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

structure Point where
  p : Q
  t : Q
  k : Q

namespace Point
variable (x : Point)

def ok := x.p.pos && x.p.lt 1 && x.t.pos && x.t.lt 1
def Paid := cost x.p.v x.t.v ≤ x.k.v

theorem range (h : x.ok = true) :
    0 < x.p.v ∧ x.p.v < 1 ∧ 0 < x.t.v ∧ x.t.v < 1 := by
  simp only [ok,Bool.and_eq_true] at h
  exact ⟨Q.pos_ok h.1.1.1,by simpa using Q.lt_iff.mp h.1.1.2,
    Q.pos_ok h.1.2,by simpa using Q.lt_iff.mp h.2⟩

theorem pay (h : x.ok = true) (hb : x.Paid) : Request cost x.p x.t x.k := by
  intro d hd _
  obtain ⟨hp,_,_,ht⟩ := x.range h
  exact (thinning hp hd x.t.nn ht).trans hb

theorem cover {p t k : Q} (h : x.ok = true) (hb : x.Paid)
    (hp : x.p.le p = true) (ht : t.le x.t = true)
    (hk : (x.k*t*t).le (k*x.t*x.t) = true) : Request cost p t k := by
  intro d hd h1
  have pp := (Q.le_iff.mp hp).trans hd
  have hh := x.pay h hb d pp h1
  obtain ⟨h₀,_,hx,hy⟩ := x.range h
  apply (scales d (h₀.trans_le pp) h1 _ hx hy _ t.nn (Q.le_iff.mp ht)).trans
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh
    (sq_nonneg _)) (sq_nonneg t.v)).trans
  have he := Q.le_iff.mp hk
  simp only [Q.mul] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he]

end Point

abbrev Tariff := ℕ → ℕ

namespace Tariff
variable (T : Tariff)

def raw (i j : ℕ) := slot (T i) j

def point (i j : ℕ) : Point :=
  let t := scaled j 100
  ⟨scaled i 1000,t,scaled (raw T i j) 100000000 * t * t⟩

def Valid := ∀ i < 1000, ∀ j < 100, 0 < raw T i j → (point T i j).Paid

def step (n : ℕ) : ℕ :=
  if n ≤ 12 then 12 else if n ≤ 18 then 18 else
  if n ≤ 22 then 22 else if n ≤ 25 then 25 else
  if n ≤ 27 then 27 else if n ≤ 29 then 29 else
  if n ≤ 31 then 31 else if n ≤ 33 then 33 else
  if n ≤ 40 then n else n+n%2

def test (p t k : Q) :=
  let i := p.n*1000/p.d
  let j := step (t.n*100/t.d)
  let x := point T i j
  decide (i < 1000) && decide (j < 100) && decide (0 < raw T i j) && x.ok &&
    x.p.le p && t.le x.t && (x.k*t*t).le (k*x.t*x.t)

theorem request {p t k : Q} (ht : Valid T) (h : test T p t k = true) :
    Request cost p t k := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,hv⟩,hok⟩,hp⟩,hr⟩,hk⟩ := h
  exact Point.cover _ hok (ht _ hi _ hj hv) hp hr hk

end Tariff
end Subthree.Regular
