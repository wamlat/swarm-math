import Subthree.CumulantLine
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Evaluate the cumulant integral by the principal logarithm.
All arguments of the logarithm lie in the open right half-plane. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

variable {z : ℂ} {c v : ℝ}

lemma H_zero (z : ℂ) : H z 0 = z^2/2 := by
  have h (x : ℝ) : HasDerivAt (fun v : ℝ => (v:ℂ)^2*(z^2/2)) (core z 0 x) x := by
    convert (((hasDerivAt_id' (x:ℂ)).pow 2).mul_const (z^2/2)).comp_ofReal using 1
    simp [core,den]
    ring
  have hi : IntervalIntegrable (core z 0) volume 0 1 := by
    unfold core den
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,div_one]
    apply Continuous.intervalIntegrable
    fun_prop
  rw [H,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) hi]
  simp

def primitive (z : ℂ) (c : ℝ) (w : ℂ) :=
  (-Complex.log (1-w*c*z)-w*c*z)/(c:ℂ)^2

lemma primitive_deriv (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hn : c ≠ 0) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => primitive z c t) (core z c v) v := by
  have he : 1-(v:ℂ)*c*z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simpa only [den,Complex.ofReal_mul] using den_pos hz (inside hv hc)
  have hd := ((hasDerivAt_id' (v:ℂ)).mul_const (c:ℂ)).mul_const z
  have hh := (((hd.const_sub 1).clog he).neg.sub hd).div_const ((c:ℂ)^2)
  have h₀ : (1-(v:ℂ)*c*z) ≠ 0 := by
    simpa only [den,Complex.ofReal_mul] using ne hz (inside hv hc)
  have h₁ := Complex.ofReal_ne_zero.mpr hn
  convert hh.comp_ofReal using 1
  · rfl
  simp only [core,den,Complex.ofReal_mul,one_mul]
  rw [eq_div_iff (pow_ne_zero _ h₁),neg_div,neg_neg,
    ← mul_div_assoc,div_mul_eq_mul_div,div_sub' h₀]
  congr 1
  ring

theorem H_log (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (hn : c ≠ 0) :
    H z c = (-Complex.log (1-c*z)-c*z)/(c:ℂ)^2 := by
  have hd (v : ℝ) (hv : v ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => primitive z c t) (core z c v) v := by
    rw [Set.uIcc_of_le zero_le_one] at hv
    exact primitive_deriv hz hc hn hv
  rw [H,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (core_int hz hc)]
  simp [primitive]

end Kernel

end Subthree.Marginal.Extreme
