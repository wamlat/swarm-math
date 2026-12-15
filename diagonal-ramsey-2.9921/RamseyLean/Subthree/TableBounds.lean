import Subthree.TilePairing

/-! Error of a single rounded pairing and the sum of these errors. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

def First (p : Form) (h : ℝ) (X : Cell) (U : Table) (k : ℕ) : Prop :=
  Accurate (U k) X (Kernel.line p.s (h*k)) (phaseAt p.z (h*k))

def Second (p : Form) (h : ℝ) (Y : Cell) (V : Table) (k : ℕ) : Prop :=
  Accurate (V k) Y (Kernel.line p.t (h*k)) (coeff h k : ℂ)

def penalty (A B : Tile) := A.err*B.mag + A.mag*B.err
def losses (n : ℕ) (U V : Table) := ∑ k ∈ Finset.range (n+1), penalty (U k) (V k)

variable {X Y : Cell} {p : Form} {h r t v w : ℝ} {k n N : ℕ} {U V : Table}

lemma pair_zero (p : Form) (u v : ℂ) : pairAt p 0 u v = pair u v := by
  simp [pairAt,pair,phaseAt]

lemma pair_scaled (p : Form) (x a : ℝ) (d e : Data) :
    pair (phaseAt p.z x * d.atFreq p.s x) ((a:ℂ)*e.atFreq p.t x) = a*(entry p d e x).re := by
  rw [pair,map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul,entry]

lemma at_term (hx : First p h X U k) (hy : Second p h Y V k)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    pair (face U r t k) (face V v w k) - penalty (U k) (V k) ≤
      coeff h k * (entry p (X.point r t) (Y.point v w) (h*k)).re := by
  unfold First at hx
  unfold Second at hy
  have he := pairAt_error p 0 (hx.mag (strip p.hs _) hr ht) (hy.interp hv hw)
    (hx.error (strip p.hs _) hr ht) (hy.error (strip p.ht _) hv hw)
  rw [pair_zero,pair_zero] at he
  exact he.trans_eq (pair_scaled p (h*k) (coeff h k) (X.point r t) (Y.point v w))

lemma sum_lower (hx : ∀ k ≤ n, First p h X U k) (hy : ∀ k ≤ n, Second p h Y V k)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    total n (face U r t) (face V v w) - losses n U V ≤
      gridSum p (X.point r t) (Y.point v w) h n := by
  rw [← quad_grid,quad,total,losses,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact at_term (hx _ hl) (hy _ hl) hr ht hv hw

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
