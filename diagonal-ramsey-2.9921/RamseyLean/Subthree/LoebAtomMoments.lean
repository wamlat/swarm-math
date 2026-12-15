import Subthree.LoebScalarAtom

/-! The centred square of a Gaussian variable contributes precisely one atom to the log transform and twice the squared variance to the second moment. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable {a t d : ℝ}

lemma Normal.integral (h : Normal ν X) (hm : Measurable X) {f : ℝ → ℝ} (hf : Measurable f)
    (hv : (∫ ω, X ω ^ 2 ∂ν) = d) :
    (∫ ω, f (X ω) ∂ν) = ∫ x, f (√d*x) ∂gaussianReal 0 1 := by
  have hn : 0 ≤ d := hv ▸ integral_nonneg fun _ => sq_nonneg _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,h,hv,← gaussian_sqrt_map hn,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem Normal.atom (h : Normal ν X) (hm : Measurable X) (hv : (∫ ω, X ω ^ 2 ∂ν) = d)
    (ht : 2*d*t < 1) :
    (∫ ω, exp (t*(X ω^2-d)) ∂ν) = exp (Marginal.atom (2*d) t) := by
  have hn : 0 ≤ d := hv ▸ integral_nonneg fun _ => sq_nonneg _
  rw [h.integral hm (f := fun x => exp (t*(x^2-d))) (by fun_prop) hv]
  exact mgf_scaled_square hn ht

lemma standard_square_var :
    (∫ x, (x^2-1)^2 ∂gaussianReal 0 1) = 2 := by
  have he := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => x^2/2)
    (by fun_prop) (f := fun y => (1/2-y)^2) (by fun_prop)
  rw [Regular.Normal.half_law,Regular.GammaLaw.variance (by norm_num : (0:ℝ) < 1/2)] at he
  have hs (x : ℝ) : (x^2-1)^2 = 4*(1/2-x^2/2)^2 := by ring
  simp_rw [hs]
  rw [integral_const_mul,← he]
  norm_num

theorem Normal.atom_second (h : Normal ν X) (hm : Measurable X)
    (hv : (∫ ω, X ω ^ 2 ∂ν) = d) :
    (∫ ω, (X ω^2-d)^2 ∂ν) = (2*d)^2/2 := by
  have hn : 0 ≤ d := hv ▸ integral_nonneg fun _ => sq_nonneg _
  have he (x : ℝ) : ((√d*x)^2-d)^2 = d^2*(x^2-1)^2 := by
    rw [mul_pow,sq_sqrt hn]
    ring
  rw [h.integral hm (f := fun x => (x^2-d)^2) (by fun_prop) hv]
  simp_rw [he]
  rw [integral_const_mul,standard_square_var]
  ring

end Subthree.Frob.Loeb
