import Subthree.CurveSlice

/-! Integer bounds for every order of the elementary estimates on
the two denominators. -/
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

namespace Curve

namespace Slice

def power (a b n w : ℕ) := quot (a*(a*D)^n) (b^n*w)
def crude (I : Slice) (f : Freq) (n : ℕ) :=
  let a := Root.hi f.r f.i
  min (power a (I.horizontal f) n (n+1)) (power a (I.diagonal f) n 1)

lemma power_le {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hx' : x ≤ val a)
    (hy : 0 < y) (hb : 0 < b) (hy' : (b:ℝ) ≤ (D:ℝ)^2*y) (n w : ℕ) :
    x*(x/y)^n/w ≤ val (power a b n w) := by
  have hd := D_pos
  have hp : x/y ≤ ((a:ℝ)*D)/b := by
    rw [div_le_div_iff₀ hy (by positivity)]
    apply (mul_le_mul hx' hy' (by positivity) (val_pos _)).trans_eq
    rw [val]
    field_simp
  have ht := pow_le_pow_left₀ (div_nonneg hx hy.le) hp n
  apply (div_le_div_of_nonneg_right (mul_le_mul hx' ht (by positivity) (val_pos _))
    (Nat.cast_nonneg (α := ℝ) w)).trans
  apply le_trans _ (val_quot _ _)
  rw [val,div_pow]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)

lemma Represents.crude_ok {I : Slice} {s : Span} {f : Freq} (h : I.Represents s)
    (hz : f.z.re ∈ Ico (0:ℝ) 1) (n : ℕ) :
    s.crude f.z n ≤ val (I.crude f n) := by
  unfold Span.crude crude
  dsimp only
  rw [val_min]
  apply min_le_min
  · have he := power_le (norm_nonneg _) (Root.freq_ok f) (s.D_pos hz) (h.pos hz)
      (h.horizontal_eq hz).le n (n+1)
    rwa [Nat.cast_add,Nat.cast_one] at he
  have he := power_le (norm_nonneg _) (Root.freq_ok f) (s.E_pos hz)
    (Root.lo_pos (h.pos hz) (I.l*f.i)) (h.diagonal_le hz) n 1
  rwa [Nat.cast_one,div_one] at he

end Slice

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
