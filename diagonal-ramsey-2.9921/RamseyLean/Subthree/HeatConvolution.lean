import Subthree.HeatDeriv

/-! Fubini for the ordinary, integrable part of the frequency
decomposition. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def encode (B : ℝ → ℝ) (u : ℝ) := ∫ y, (B y:ℂ) * oscillation (-y) u

def spread (D : ℝ) (B : ℝ → ℝ) (x y u : ℝ) :=
  (B y:ℂ) * damper D u * oscillation (x-y) u

variable {D : ℝ} {B : ℝ → ℝ}

lemma spread_int (hd : 0 < D) (hb : Integrable B) (x : ℝ) :
    Integrable (Function.uncurry (spread D B x)) (volume.prod volume) := by
  have hi : Integrable (fun z : ℝ × ℝ => (B z.1:ℂ) * damper D z.2)
      (volume.prod volume) := hb.ofReal.mul_prod (damp_int hd)
  have hc : Continuous (fun z : ℝ × ℝ => oscillation (x-z.1) z.2) := by unfold oscillation; fun_prop
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by simp [osc_norm]

lemma encode_freq (D : ℝ) (B : ℝ → ℝ) (x u : ℝ) :
    (∫ y, spread D B x y u) = damper D u * encode B u * oscillation x u := by
  rw [encode,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have he : oscillation (x-y) u = oscillation (-y) u * oscillation x u := by
    unfold oscillation
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [spread,he]
  ring

lemma encode_int (hd : 0 < D) (hb : Integrable B) :
    Integrable (fun u => damper D u * encode B u) := by
  have hi : Integrable (fun u => ∫ y, spread D B 0 y u) := (spread_int hd hb 0).integral_prod_right
  simpa only [encode_freq,oscillation,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    mul_one] using hi

lemma spread_time (hd : 0 < D) (B : ℝ → ℝ) (x y : ℝ) :
    (∫ u, spread D B x y u) = ((B y * heat D (x-y):ℝ):ℂ) := by
  simp only [spread,mul_assoc]
  rw [integral_const_mul,damp_integral hd,Complex.ofReal_mul]

lemma encode_read (hd : 0 < D) (hb : Integrable B) (x : ℝ) :
    readout (fun u => damper D u * encode B u) x = ∫ y, B y * heat D (x-y) := by
  have he := integral_integral_swap (f := spread D B x) (spread_int hd hb x)
  simp_rw [encode_freq,spread_time hd] at he
  rw [read_complex (encode_int hd hb),← he,integral_complex_ofReal,Complex.ofReal_re]


end Inverse

end Subthree.Marginal.Extreme
