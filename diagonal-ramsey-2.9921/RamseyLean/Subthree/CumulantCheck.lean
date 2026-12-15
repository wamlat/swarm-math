import Subthree.IntegerCumulant

/-! Verified magnitude of the error in an integer approximation to
a single value of H. The test for scale zero needs no logarithm. -/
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

def Ticket.kernel (t : Ticket) (f : Freq) (c : ℕ) :=
  if c = 0 then f.gauss.code else (t.raw f c).code

def Ticket.check (t : Ticket) (f : Freq) (c : ℕ) :=
  if c = 0 then f.gauss.ok else
    f.ok && scaleOK c && t.ok f c && (t.raw f c).ok

theorem gaussian_error {f : Freq} (hf : f.gauss.ok = true) :
    ‖f.gauss.code.v - H f.z 0‖ ≤ 2/(D:ℝ) := by
  rw [norm_sub_rev,← gauss_eq]
  exact f.gauss.error hf

def prec : ℕ := 2500000000000000

lemma prec_lt : val prec = 1/400000000000 := by norm_num [prec,val,D]

theorem Ticket.sound {f : Freq} {c : ℕ} {t : Ticket} (h : t.check f c = true) :
    ‖(t.kernel f c).v - H f.z (val c)‖ ≤ val prec := by
  rw [Ticket.check] at h
  rw [Ticket.kernel]
  split_ifs at h ⊢
  · rename_i he
    rw [he,show val 0 = 0 by simp [val]]
    exact (gaussian_error h).trans (by norm_num [val,prec,D])
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf,hc⟩,ht⟩,hu⟩ := h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t.raw f c).value _).trans
  rw [norm_sub_rev _ (t.raw f c).value]
  have hx := (t.raw f c).error hu
  have hy := Ticket.cumulant ht hf hc
  rw [← raw_eq t f hc] at hy
  exact (add_le_add hx hy).trans_eq (by norm_num [val,prec,D])

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
