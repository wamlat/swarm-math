import Subthree.FeeSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Moments of a bounded variable under an exponential change of
density. All derivatives below are established under the integral. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

def term (j : ℕ) (s x : ℝ) := x^j * exp (-s*x)

def M (ν : Measure ℝ) (j : ℕ) (s : ℝ) := ∫ x, term j s x ∂ν

def mean (ν : Measure ℝ) (s : ℝ) := M ν 1 s / M ν 0 s

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def Supported (ν : Measure ℝ) : Prop := ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1

omit [IsProbabilityMeasure ν] in
lemma meas (j : ℕ) (s : ℝ) : AEStronglyMeasurable (term j s) ν := by
  apply Measurable.aestronglyMeasurable
  unfold term
  fun_prop

lemma norm_term {s x : ℝ} (j : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖term j s x‖ ≤ exp |s| := by
  have h1 := hx.1
  have h2 := hx.2
  have hl : -s*x ≤ |s| :=
    (mul_le_mul_of_nonneg_right (neg_le_abs s) h1.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) h2.le)
  unfold term
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ h1.le h2.le)).trans
    (exp_le_exp.mpr hl)

lemma integrable (hs : Supported ν) (j : ℕ) (s : ℝ) : Integrable (term j s) ν :=
  (integrable_const (exp |s|)).mono' (meas j s)
    (hs.mono (fun _ hx => norm_term j hx))

lemma deriv_term (j : ℕ) (s x : ℝ) :
    HasDerivAt (fun t => term j t x) (-term (j+1) s x) s := by
  unfold term
  convert ((((hasDerivAt_id' s).neg.mul_const x).exp).const_mul (x^j)) using 1
  simp only [Pi.neg_apply]
  ring

theorem deriv_M (hs : Supported ν) (j : ℕ) (s : ℝ) :
    HasDerivAt (M ν j) (-M ν (j+1) s) s := by
  let d (t x : ℝ) := -term (j+1) t x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := term j) (F' := d) (bound := fun _ => exp (|s|+1))
    (Metric.ball_mem_nhds s (show (0:ℝ) < 1 by norm_num))
    (Eventually.of_forall (meas j)) (integrable hs j s) (meas _ _).neg
    (by
      filter_upwards [hs] with x hx t ht
      rw [Metric.mem_ball,Real.dist_eq] at ht
      have hl : |t| ≤ |s|+1 := by linarith only [ht,abs_sub_abs_le_abs_sub t s]
      dsimp only [d]
      rw [norm_neg]
      exact (norm_term _ hx).trans (exp_le_exp.mpr hl))
    (integrable_const _) (Eventually.of_forall (fun x t _ => deriv_term j t x))
  unfold M
  rw [← integral_neg]
  exact h.2

lemma positive_integral {g : ℝ → ℝ} (hi : Integrable g ν)
    (hp : ∀ᵐ x ∂ν, 0 < g x) : 0 < ∫ x, g x ∂ν := by
  have hn : 0 ≤ᵐ[ν] g := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have eq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  obtain ⟨x,hx,ex⟩ := (hp.and eq).exists
  exact hx.ne' ex

lemma M_pos (hs : Supported ν) (j : ℕ) (s : ℝ) : 0 < M ν j s := by
  apply positive_integral (integrable hs j s)
  filter_upwards [hs] with x hx
  have h := hx.1
  unfold term
  positivity

lemma M_drop (hs : Supported ν) (s : ℝ) : M ν 2 s < M ν 1 s := by
  apply sub_pos.mp
  unfold M
  rw [← integral_sub (integrable hs _ _) (integrable hs _ _)]
  apply positive_integral ((integrable hs 1 s).sub (integrable hs 2 s))
  filter_upwards [hs] with x hx
  simp only [Pi.sub_apply,term,pow_one]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right (by nlinarith [hx.1,hx.2]) (exp_pos _))

end Subthree.Regular.Tilt
