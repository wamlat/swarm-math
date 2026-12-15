import Subthree.PricePoint
import Subthree.RateAudit

/-! The first thousand indices are tariff rows. Subsequent indices
refer to requests with their original rational parameters. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def row (i : ℕ) : List Point :=
  if i < 1000 then
    if rates i = 0 then [] else
      ((List.range 100).filter fun j => decide (0 < Tariff.raw rates i j)).map
        (Tariff.point rates i)
  else singles[i-1000]?.toList

def testSmall (p : Q) (ps : List Point) (w j : ℕ) : Bool :=
  let a := w / (10^35)^j % (10^35)
  let x := a % (10^15) * 10^12
  let b := (a / (10^15)) % (10^17) * 10^9
  let n := a / (10^32)
  tangent p (j+1) x n b && ps.all fun z => check z b 2 (j+1)

def common (p : Q) (ps : List Point) : Bool :=
  ps.all fun z => z.ok && z.p.eq p

def small (i w : ℕ) :=
  match row i with
  | [] => true
  | z::zs => common z.p (z::zs) && (List.range 127).all (testSmall z.p (z::zs) w)

def batch (f : ℕ → ℕ → Bool) (l r : ℕ) : List ℕ → Bool
  | [] => decide (l = r)
  | w::ws => f l w && batch f (l+1) r ws

def Complete (f : ℕ → ℕ → Bool) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i < r → ∃ w, f i w = true

theorem of_batch {f : ℕ → ℕ → Bool} {l r : ℕ} (ws : List ℕ)
    (h : batch f l r ws = true) : Complete f l r := by
  induction ws generalizing l with
  | nil =>
    simp only [batch,decide_eq_true_eq] at h
    intro i hi hj
    omega
  | cons w ws ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro i hi hj
    rcases hi.eq_or_lt with hli|hli
    · subst i
      exact ⟨w,h.1⟩
    exact ih h.2 i hli hj

theorem Complete.join {f : ℕ → ℕ → Bool} {l m r : ℕ}
    (a : Complete f l m) (b : Complete f m r) : Complete f l r := by
  intro i hi hj
  rcases lt_or_ge i m with h|h
  · exact a i hi h
  exact b i h hj

end Enclose
end Subthree.Regular
