import Subthree.GaussianEnvelope
import Subthree.AnalyticCumulant

/-! An entire family of frequency integrals. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


structure Signal (s : ℝ) (A : ℝ → ℂ) : Prop where
  valid : s ∈ Ico (0:ℝ) 1
  cont : Continuous A
  decay : ∃ M D : ℝ, 0 ≤ M ∧ 0 < D ∧ ∀ u, ‖A u‖ ≤ M*exp (-D*u^2)

def waveFn (s : ℝ) (A : ℝ → ℂ) (k : ℕ) (z : ℂ) (u : ℝ) :=
  A u * line s u ^ k * Complex.exp (line s u * z)

def shifted (s : ℝ) (A : ℝ → ℂ) (k : ℕ) (z : ℂ) := ∫ u, waveFn s A k z u

variable {s : ℝ} {A : ℝ → ℂ}

lemma wave_deriv (s : ℝ) (A : ℝ → ℂ) (k : ℕ) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun w => waveFn s A k w u) (waveFn s A (k+1) z u) z := by
  convert (((hasDerivAt_id' z).const_mul (line s u)).cexp.const_mul (A u * line s u ^ k)) using 1
  · rfl
  · unfold waveFn
    ring

namespace Signal
variable (h : Signal s A)
include h

lemma wave_cont (k : ℕ) (z : ℂ) : Continuous (waveFn s A k z) := by
  have := h.cont
  unfold waveFn line
  fun_prop

lemma envelope (k : ℕ) (R : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ u z, ‖z‖ ≤ R → ‖waveFn s A k z u‖ ≤ g u := by
  obtain ⟨M,D,hM,hD,he⟩ := h.decay
  refine ⟨_,(integrable_gauss (half_pos hD) k).const_mul
    (M*2^k*exp (R + R^2/(2*D))),?_⟩
  intro u z hz
  rw [waveFn,norm_mul,norm_mul,norm_pow,Complex.norm_exp]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (he u) (line_power h.valid u k)
    (pow_nonneg (norm_nonneg _) _) (by positivity)) (exp_pos _).le)
  calc
    _ = M*2^k*(1+|u|^k) * exp (-D*u^2 + (line s u*z).re) := by rw [exp_add]; ring
    _ ≤ M*2^k*(1+|u|^k) * exp (R + R^2/(2*D) + -(D/2)*u^2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (shift_bound h.valid hD hz u)) (by positivity)
    _ = _ := by rw [exp_add]; ring

lemma wave_int (k : ℕ) (z : ℂ) : Integrable (waveFn s A k z) := by
  obtain ⟨g,hg,hb⟩ := h.envelope k ‖z‖
  exact hg.mono' (h.wave_cont k z).aestronglyMeasurable (Eventually.of_forall fun u => hb u z le_rfl)

lemma derivative (k : ℕ) (z : ℂ) :
    HasDerivAt (shifted s A k) (shifted s A (k+1) z) z := by
  obtain ⟨g,hg,hb⟩ := h.envelope (k+1) (‖z‖+1)
  have hs : {w : ℂ | ‖w‖ < ‖z‖+1} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := waveFn s A k)
    (F' := waveFn s A (k+1)) (bound := g) hs
    (Eventually.of_forall fun w => (h.wave_int k w).aestronglyMeasurable) (h.wave_int k z)
    (h.wave_int _ z).aestronglyMeasurable
    (Eventually.of_forall fun u w hw => hb u w (le_of_lt hw)) hg
    (Eventually.of_forall fun u w _ => wave_deriv s A k w u)).2

lemma analytic (k : ℕ) : AnalyticOnNhd ℂ (shifted s A k) Set.univ :=
  DifferentiableOn.analyticOnNhd
    (fun z _ => (h.derivative k z).differentiableAt.differentiableWithinAt) isOpen_univ

def curve (h : Signal s A) : Curve where
  g x := (shifted s A 0 x).re
  d x := (shifted s A 1 x).re
  e x := (shifted s A 2 x).re
  j x := (shifted s A 3 x).re
  first x := (h.derivative 0 x).real_of_complex
  second x := (h.derivative 1 x).real_of_complex
  third x := (h.derivative 2 x).real_of_complex

end Signal

end Kernel

end Subthree.Marginal.Extreme
