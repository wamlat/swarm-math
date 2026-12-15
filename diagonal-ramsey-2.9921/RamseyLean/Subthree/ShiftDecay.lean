import Subthree.ShiftSignal

/-! Exponential growth along the real line gives decay in the
negative direction for each derivative. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


variable {s : ℝ} {A : ℝ → ℂ}

def size (s : ℝ) (A : ℝ → ℂ) (k : ℕ) := ∫ u, ‖A u * line s u ^ k‖

lemma wave_real_norm (s : ℝ) (A : ℝ → ℂ) (k : ℕ) (x u : ℝ) :
    ‖waveFn s A k x u‖ = ‖A u * line s u ^ k‖ * exp (base s*x) := by
  rw [waveFn,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,line_re]

lemma base_pos (hs : s ∈ Ico (0:ℝ) 1) : 0 < base s :=
  half_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1)

lemma shift_estimate (s : ℝ) (A : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    |(shifted s A k x).re| ≤ size s A k * exp (base s*x) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [wave_real_norm]
  rw [integral_mul_const,size]

namespace Signal
variable (h : Signal s A)
include h

lemma moment (k : ℕ) : Integrable (fun u => A u * line s u ^ k) := by
  have he : waveFn s A k 0 = (fun u => A u * line s u ^ k) := by
    ext u; simp [waveFn]
  rw [← he]
  exact h.wave_int k 0

lemma vanish (k : ℕ) : Tendsto (fun x : ℝ => (shifted s A k x).re) atBot (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.pos_mul_atBot (base_pos h.valid) (tendsto_id (α := ℝ)))
  have hh : Tendsto (fun x => size s A k * exp (base s*x)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using he.const_mul (size s A k)
  exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact shift_estimate _ _ _ _) hh

lemma growth : h.curve.Growth (base s) (size s A 1) :=
  ⟨(base_pos h.valid).le,(base_range h.valid).2,integral_nonneg (fun _ => norm_nonneg _),
    shift_estimate s A 1⟩

end Signal

end Kernel

end Subthree.Marginal.Extreme
