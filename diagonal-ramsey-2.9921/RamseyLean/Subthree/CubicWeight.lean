import Subthree.HalfTails

/-! The cubic multiplier, before Gaussian smoothing. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def raw (s u : ℝ) := (Kernel.weight u:ℂ) * Kernel.line s u ^ 3

lemma raw_damped (s D u : ℝ) : baseFn s D u = damper D u * raw s u := by
  simp only [baseFn,damper,raw,Complex.ofReal_mul]
  ring

lemma raw_eq (s u : ℝ) :
    raw s u = ((1+(s:ℂ))/2 + (1-s)*freq u)^3 /
      ((1/2-freq u)*(1/2+freq u)) := by
  have he : (1/2-freq u)*(1/2+freq u) = ((1/4+u^2:ℝ):ℂ) := by
    rw [mul_comm,← sq_sub_sq,freq,mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [he,raw,Kernel.weight_eq,Complex.ofReal_inv,Kernel.line,Kernel.base]
  push_cast
  unfold freq
  ring

lemma ne_sub {p : ℝ} (hp : 0 < p) (u : ℝ) : (p:ℂ)-freq u ≠ 0 := by
  intro he
  exact hp.ne' (by simpa [freq] using congrArg Complex.re he)

lemma ne_add {p : ℝ} (hp : 0 < p) (u : ℝ) : (p:ℂ)+freq u ≠ 0 :=
  pole_ne hp.ne' u

def radius : ℂ := 1/2
lemma radius_eq : radius = 1/2 := rfl

lemma low_sub (u : ℝ) : radius-freq u ≠ 0 := by
  simpa [radius] using ne_sub (by norm_num : (0:ℝ)<1/2) u

lemma low_add (u : ℝ) : radius+freq u ≠ 0 := by
  simpa [radius] using ne_add (by norm_num : (0:ℝ)<1/2) u

lemma raw_expansion {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : Expansion (raw s) := by
  have hh : 1/(2:ℝ) < 1 := by norm_num
  have hb := pow_nonneg hs.1 3
  refine ⟨(1-s)^3,-3*Kernel.base s*(1-s)^2,_,pow_nonneg (sub_nonneg.mpr hs.2.le) _,
    halves_tail hh hb (le_refl 0) (show 0 ≤ s^3 + 0 by simpa using hb) 1,?_⟩
  intro u
  rw [encode_halves hh,raw_eq,Kernel.base]
  push_cast
  simp only [zero_div,add_zero]
  rw [← radius_eq]
  field_simp [low_sub u,low_add u]
  unfold radius
  ring


end Inverse

end Subthree.Marginal.Extreme
