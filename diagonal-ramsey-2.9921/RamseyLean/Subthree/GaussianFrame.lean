import Subthree.Radius
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-! Recover the joint Gaussian law from the nonnegative Laplace
integrals in a frame. This includes the extra linear coordinate. -/
noncomputable section
namespace Subthree.Regular
open Real ProbabilityTheory MeasureTheory WithLp Finset
open scoped NNReal RealInnerProductSpace ENNReal

structure GaussianCoordinates {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  laplace : ∀ a : ι → ℝ, (∫⁻ w, ENNReal.ofReal (exp (∑ i, a i * X i w)) ∂μ) =
    ENNReal.ofReal (exp ((∑ i, (a i)^2)/2))

namespace GaussianCoordinates
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h : GaussianCoordinates μ X)

include h

lemma lin (a : ι → ℝ) : μ.map (fun w => ∑ i, a i * X i w) =
    gaussianReal 0 ⟨∑ i, (a i)^2,by positivity⟩ := by
  let Y := fun w => ∑ i, a i * X i w
  let v : ℝ≥0 := ⟨∑ i, (a i)^2,by positivity⟩
  have hm : Measurable Y := by have := h.meas; unfold Y; fun_prop
  have hg : mgf Y μ = mgf id (gaussianReal 0 v) := by
    funext t
    rw [mgf_id_gaussianReal]
    simp only [mgf,zero_mul,zero_add]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => (exp_pos _).le)) (by fun_prop)]
    have he := h.laplace (fun i => t*a i)
    simp only [mul_assoc,← Finset.mul_sum,mul_pow] at he
    unfold Y
    rw [he,ENNReal.toReal_ofReal (exp_pos _).le]
    change exp _ = exp ((∑ i, (a i)^2)*t^2/2)
    rw [mul_comm (t^2)]
  have he : complexMGF Y μ = complexMGF id (gaussianReal 0 v) := by
    funext z
    apply eqOn_complexMGF_of_mgf hg
    simp [integrableExpSet_eq_of_mgf hg]
  simpa only [Measure.map_id] using
    Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id he

lemma margin (i : ι) : μ.map (X i) = gaussianReal 0 1 := by
  classical
  simpa [ite_mul,ite_pow] using! h.lin (fun j => if i = j then 1 else 0)

theorem independent : iIndepFun X μ := by
  apply (iIndepFun_iff_charFun_pi (fun i => (h.meas i).aemeasurable (μ := μ))).2
  intro t
  let Y := fun w => ∑ i, t.ofLp i * X i w
  have hm : Measurable Y := by have := h.meas; unfold Y; fun_prop
  have hT : Measurable (fun w => toLp 2 (fun i => X i w)) :=
    (measurable_toLp 2 _).comp (Measurable.of_eval h.meas)
  have he : charFun (μ.map (fun w => toLp 2 (fun i => X i w))) t = charFun (μ.map Y) 1 := by
    rw [charFun_apply,charFun_apply_real,integral_map hT.aemeasurable (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    rw [real_inner_comm,PiLp.inner_apply]
    simp only [Real.inner_apply,Complex.ofReal_one,one_mul,Y]
  rw [he]
  unfold Y
  rw [h.lin]
  refine (charFun_gaussianReal (μ := 0)
    (v := ⟨∑ i, (t.ofLp i)^2,by positivity⟩) 1).trans ?_
  simp only [h.margin,charFun_gaussianReal,NNReal.coe_one,Complex.ofReal_one,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,one_pow,mul_one,one_mul,
    ← Complex.exp_sum,Finset.sum_neg_distrib]
  change Complex.exp (-(((∑ i, (t.ofLp i)^2 : ℝ) : ℂ)/2)) = _
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Finset.sum_div]

end GaussianCoordinates

namespace Frame
variable {n : ℕ} (G : Frame n)

def all : Option (Fin n) → G.Ω → ℝ
  | none => G.Z
  | some i => G.W i

theorem joint : GaussianCoordinates G.μ G.all where
  meas := by
    rintro (_|i)
    · exact G.measZ
    · exact G.measW i
  laplace a := by
    simp only [Fintype.sum_option,all]
    exact G.law _ _

theorem standard (i : Fin n) : G.μ.map (G.W i) = gaussianReal 0 1 :=
  G.joint.margin (some i)

theorem normal : G.μ.map G.Z = gaussianReal 0 1 := G.joint.margin none

theorem independent : iIndepFun G.W G.μ :=
  G.joint.independent.precomp (g := some) (Option.some_injective _)

end Frame
end Subthree.Regular
