import Reduction
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Positive association dominates the independent marginal comparison.
The layer integral is nonnegative and needs no moment bound. -/
noncomputable section
namespace Subthree.Compare
open Real MeasureTheory
open scoped ENNReal

abbrev Plane := ℝ × ℝ

def independent (μ : Measure Plane) := (μ.map Prod.fst).prod (μ.map Prod.snd)

/-- The product of marginal expectations written as an integral against
the product measure. -/
def Associated (μ : Measure Plane) : Prop :=
  ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g → Monotone f → Monotone g →
    (∫⁻ x, f x.1 * g x.2 ∂independent μ) ≤ ∫⁻ x, f x.1 * g x.2 ∂μ

structure Test where
  u : ℝ
  v : ℝ
  t : ℝ
  s : ℝ
  hu : 0 < u
  hv : 0 < v
  ht : t ∈ Set.Icc (0:ℝ) 1
  hs : s ∈ Set.Icc (0:ℝ) 1

def layer (w t x z : ℝ) : ℝ≥0∞ :=
  if 0 < z ∧ z ≤ w * exp ((1-t)*x) then ENNReal.ofReal (exp (t*x)) else 0

lemma layer_meas (w t : ℝ) : Measurable (fun a : ℝ × ℝ => layer w t a.1 a.2) := by
  unfold layer
  apply Measurable.ite _ _ measurable_const
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_const.mul ((measurable_const.mul measurable_fst).exp)))
  · exact ((measurable_const.mul measurable_fst).exp).ennreal_ofReal

lemma layer_mono {w t : ℝ} (hw : 0 < w) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    Monotone (fun x => layer w t x z) := by
  intro x y h
  dsimp only
  unfold layer
  split
  · rename_i he
    have hl := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2))) hw.le
    rw [ite_eq_left ⟨he.1,he.2.trans hl⟩]
    exact ENNReal.ofReal_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.1))
  · exact bot_le

namespace Test
variable (T : Test)

def red (a : Plane) := T.u * exp (a.1 + T.t*a.2)
def blue (a : Plane) := T.v * exp (T.s*a.1 + a.2)
def score (a : Plane) := ENNReal.ofReal (min (T.red a) (T.blue a))

lemma measurable : Measurable T.score := by
  unfold score red blue
  fun_prop

def layers (a : Plane) (z : ℝ) :=
  layer T.u T.s a.1 z * layer T.v T.t a.2 z

lemma expand (a : Plane) : T.score a = ∫⁻ z : ℝ, T.layers a z := by
  let b := min (T.u*exp ((1-T.s)*a.1)) (T.v*exp ((1-T.t)*a.2))
  let k := exp (T.s*a.1) * exp (T.t*a.2)
  have hk : 0 < k := mul_pos (exp_pos _) (exp_pos _)
  have he : T.layers a = (Set.Ioc 0 b).indicator (fun _ => ENNReal.ofReal k) := by
    funext z
    simp only [layers,layer,Set.indicator,Set.mem_Ioc,b,le_min_iff,k,
      ENNReal.ofReal_mul (exp_pos _).le]
    split_ifs <;> simp_all
  rw [he,lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,sub_zero,
    ← ENNReal.ofReal_mul hk.le]
  unfold score b
  rw [mul_min_of_nonneg _ _ hk.le]
  have e₁ : k * (T.u * exp ((1-T.s)*a.1)) = T.red a := by
    unfold k red
    rw [mul_left_comm,← exp_add,← exp_add]
    congr 2
    ring
  have e₂ : k * (T.v * exp ((1-T.t)*a.2)) = T.blue a := by
    unfold k blue
    rw [mul_left_comm,← exp_add,← exp_add]
    congr 2
    ring
  rw [e₁,e₂]

lemma integrate (μ : Measure Plane) [IsFiniteMeasure μ] :
    (∫⁻ a, T.score a ∂μ) = ∫⁻ z : ℝ, ∫⁻ a, T.layers a z ∂μ := by
  simp_rw [T.expand]
  apply lintegral_lintegral_swap
  exact (((layer_meas T.u T.s).comp
    ((measurable_fst.fst).prodMk measurable_snd)).mul ((layer_meas T.v T.t).comp
    ((measurable_fst.snd).prodMk measurable_snd))).aemeasurable

theorem associated {μ : Measure Plane} [IsFiniteMeasure μ] (h : Associated μ) :
    (∫⁻ a, T.score a ∂independent μ) ≤ ∫⁻ a, T.score a ∂μ := by
  let : IsFiniteMeasure (independent μ) := by unfold independent; infer_instance
  rw [T.integrate,T.integrate]
  apply lintegral_mono
  intro z
  exact h (fun x => layer T.u T.s x z) (fun y => layer T.v T.t y z)
    ((layer_meas _ _).comp (measurable_id.prodMk measurable_const))
    ((layer_meas _ _).comp (measurable_id.prodMk measurable_const))
    (layer_mono T.hu T.hs z) (layer_mono T.hv T.ht z)

end Test
end Subthree.Compare
