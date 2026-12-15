import Subthree.IntegerResidual

/-! Logarithm verification uses no evaluated logarithm as a trusted
input. For scales at least a thousandth, the uniform normalized
cumulant error is below 2.5 times ten to the minus twelve. -/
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

def scaleOK (c : ℕ) := decide (D ≤ 1000*c ∧ c ≤ D)

variable {f : Freq} {t : Ticket} {c : ℕ}

lemma scale_mem (hc : scaleOK c = true) : val c ∈ Icc (1/1000:ℝ) 1 := by
  obtain ⟨hl,hh⟩ := (of_decide_eq_true hc : D ≤ 1000*c ∧ c ≤ D)
  have hu : (D:ℝ) ≤ 1000*c := by exact_mod_cast hl
  exact ⟨(le_div_iff₀ D_pos).mpr (by linarith only [hu]),(val_unit hh).2⟩

lemma scale_pos (hc : scaleOK c = true) : 0 < val c :=
  lt_of_lt_of_le (by norm_num) (scale_mem hc).1

lemma Ticket.ok_y (ht : t.ok f c = true) : t.y ≤ 2*D := by
  rw [Ticket.ok,Bool.and_eq_true] at ht
  exact of_decide_eq_true ht.1

lemma Ticket.small (ht : t.ok f c = true) : |t.w.im| ≤ 2 := by
  rw [w_im,abs_neg,abs_of_nonneg (val_pos _)]
  exact val_bound (ok_y ht)

lemma Ticket.residual (ht : t.ok f c = true) :
    ‖t.p.v - Kernel.den f.z (val c)‖ ≤ 100000000/(D:ℝ) := by
  rw [Ticket.ok,Bool.and_eq_true] at ht
  exact miss_bound (of_decide_eq_true ht.2)

theorem Ticket.logarithm (ht : t.ok f c = true) (hf : f.ok = true) (hc : c ≤ D) :
    ‖Complex.log (Kernel.den f.z (val c)) - t.w‖ ≤ 2448000032/(D:ℝ) := by
  have he := (norm_sub_le_norm_sub_add_norm_sub _ t.p.v _).trans
    (add_le_add (Ticket.exact (Ticket.ok_y ht)) (Ticket.residual ht))
  apply (log_bound (den_lb (Freq.range hf) (val_unit hc)) (Ticket.small ht) he (by norm_num [D])).trans
  norm_num [D]

theorem Ticket.cumulant (ht : t.ok f c = true) (hf : f.ok = true) (hc : scaleOK c = true) :
    ‖estimate f.z (val c) t.w - H f.z (val c)‖ ≤ 2499999999999998/(D:ℝ) := by
  have hp := scale_pos hc
  have hu := scale_mem hc
  apply (estimate_error (Freq.range hf) ⟨hp.le,hu.2⟩ (Ticket.small ht) (Ticket.exact (Ticket.ok_y ht))
    (Ticket.residual ht) (by norm_num [D])).trans
  apply (div_le_div_of_nonneg_left (by have := D_pos; positivity)
    (by norm_num : 0 < (1/1000:ℝ)^2) (pow_le_pow_left₀ (by norm_num) hu.1 2)).trans
  norm_num [D]

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
