import Subthree.GridError
import Subthree.ExpBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational enclosure of the two boundary masses. The real
logarithms cancel before arithmetic evaluation. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Arithmetic
open Numeric Kernel

def ratio (a b : ℕ) := num a / num b
def lowerExp (x : Q) := if x.elo.pos then x.elo else 1
def powQ (x : Q) (n : ℕ) : Q := ⟨x.n^n,x.d^n,Nat.pow_pos x.hd⟩
def gap (s r : Q) := (1-s)*r
def peak (s r : Q) := 1 / (gap s r * lowerExp (1-gap s r))
def lo := ratio 7 100
def hi := ratio 93 100

lemma ratio_val (a b : ℕ) : (ratio a b).v = (a:ℝ)/b := by simp [ratio]
lemma pow_val (x : Q) (n : ℕ) : (powQ x n).v = x.v^n := by
  simp [powQ,Q.v,div_pow]

lemma lowerExp_pos (x : Q) : 0 < (lowerExp x).v := by
  unfold lowerExp
  split
  · exact Q.pos_ok ‹_›
  simp

lemma lowerExp_le (x : Q) : (lowerExp x).v ≤ exp x.v := by
  unfold lowerExp
  split
  · exact x.elo_ok
  rw [Q.one]
  exact Real.one_le_exp_iff.mpr x.nn

variable {s r : Q} {y : ℝ}

lemma gap_eq (hs : s.v ∈ Ico (0:ℝ) 1) (hr : r.v = 1/2+y) :
    (gap s r).v = 1-realPart s.v y := by
  rw [gap,Q.mul,Q.sub (hs.2.le.trans_eq Q.one.symm),Q.one,hr,realPart,base]
  ring

lemma peak_bound (hs : s.v ∈ Ico (0:ℝ) 1) (hy : |y| < 1/2) (hr : r.v = 1/2+y) :
    exp (height (realPart s.v y)) ≤ (peak s r).v := by
  have hg := gap_eq hs hr
  have h := realPart_mem hs hy
  have hn : 0 < (gap s r).v := hg.symm ▸ sub_pos.mpr h.2
  have he : (1-gap s r).v = realPart s.v y := by
    rw [Q.sub (by rw [hg,Q.one]; linarith [h.1]),Q.one,hg]
    ring
  have hv := lowerExp_le (1-gap s r)
  rw [he] at hv
  rw [height,exp_sub,exp_neg,Real.exp_log (sub_pos.mpr h.2),← hg,peak,Q.div,Q.mul,Q.one,
    ← one_div,div_div]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hn (lowerExp_pos _))
    (mul_le_mul_of_nonneg_left hv hn.le)

lemma lo_eq : lo.v = 1/2+(-theta) := by norm_num [lo,ratio_val,theta]
lemma hi_eq : hi.v = 1/2+theta := by norm_num [hi,ratio_val,theta]


end Arithmetic

end Sampling

end Subthree.Marginal.Extreme
