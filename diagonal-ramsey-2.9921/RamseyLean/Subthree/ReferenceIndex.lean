import Subthree.PatchBlock
import Subthree.NormRoot

/-! The index required in the modulus bound is determined using
only the two integer frequency coordinates. -/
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

lemma val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le

lemma val_add (a b : ℕ) : val (a+b) = val a + val b := by rw [val,Nat.cast_add,add_div]; rfl

lemma val_min (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (val_mono h)]
  rw [min_eq_right h,min_eq_right (val_mono h)]

lemma val_max (a b : ℕ) : val (max a b) = max (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (val_mono h)]
  rw [max_eq_left h,max_eq_left (val_mono h)]

namespace Grid

def ref (G : Grid) (k : ℕ) :=
  let f := frequency G.s G.h k
  if f.r^2 ≤ 3*f.i^2 then k else 0

lemma ref_le (G : Grid) (k : ℕ) : G.ref k ≤ k := by
  unfold ref
  dsimp
  split <;> omega

lemma select (p : Freq) : p.z.re^2 ≤ 3*p.z.im^2 ↔ p.r^2 ≤ 3*p.i^2 := by
  rw [Freq.re,Freq.im,val,val,div_pow,div_pow,← mul_div_assoc,
    div_le_div_iff_of_pos_right (pow_pos D_pos 2)]
  norm_cast

lemma zero_axis (G : Grid) (k : ℕ) : G.axis 0 = ((G.axis k).re:ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,axis,axis,line_re,line_re]
  rw [axis,line_im,freq,Complex.ofReal_im,Nat.cast_zero,mul_zero,mul_zero]

lemma Valid.refPoint_eq {G : Grid} {n : ℕ} (hg : G.Valid n) (k : ℕ) :
    refPoint (G.axis k) = G.axis (G.ref k) := by
  have he : (frequency G.s G.h k).z = G.axis k := frequency_eq hg.s_bound _ _
  have hh := select (frequency G.s G.h k)
  rw [he] at hh
  simp only [refPoint,hh,ref]
  split
  · rfl
  exact (G.zero_axis k).symm

end Grid

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
