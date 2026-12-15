import Subthree.SeriesExp

/-! The frequencies in the finite rules have exact fixed-point
coordinates, including the offset of the real part. -/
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

structure Freq where
  r : ℕ
  i : ℕ

def Freq.z (p : Freq) := (val p.r:ℂ) + (val p.i:ℂ)*Complex.I
def Freq.ok (p : Freq) := decide (8*p.r ≤ 7*D)

lemma Freq.re (p : Freq) : p.z.re = val p.r := by simp [z]
lemma Freq.im (p : Freq) : p.z.im = val p.i := by simp [z]

lemma Freq.range {p : Freq} (h : p.ok = true) : p.z.re ∈ Icc (0:ℝ) (7/8) := by
  rw [re]
  refine ⟨val_pos _,?_⟩
  have hh : 8*(p.r:ℝ) ≤ 7*D := by exact_mod_cast (of_decide_eq_true h : 8*p.r ≤ 7*D)
  rw [val,div_le_iff₀ D_pos]
  linarith only [hh]

def frequency (s h k : ℕ) : Freq :=
  ⟨(1000+s)*500000000000000000000000,(1000-s)*h*k*1000000000000000000000⟩

theorem frequency_eq {s : ℕ} (hs : s ≤ 1000) (h k : ℕ) :
    (frequency s h k).z = Kernel.line ((s:ℝ)/1000) ((h:ℝ)/1000*k) := by
  apply Complex.ext
  · rw [Freq.re,line_re,base,frequency,val,D]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [Freq.im,line_im,frequency,val,D]
  simp only [Nat.cast_mul,Nat.cast_sub hs,Nat.cast_pow,Nat.cast_ofNat]
  ring

lemma val_unit {c : ℕ} (hc : c ≤ D) : val c ∈ Icc (0:ℝ) 1 :=
  ⟨val_pos _,(div_le_one D_pos).mpr (by exact_mod_cast hc)⟩

def delta (a b : ℕ) := (a-b)+(b-a)

lemma distance (a b : ℕ) : |(a:ℝ)-b| = (delta a b:ℝ) := by
  rcases le_total a b with h|h
  · rw [delta,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  rw [delta,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast h)

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
