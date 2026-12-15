import Subthree.Direct

/-! Second moment from rational single tests. Use Fatou on the
nonnegative Taylor remainder. No two-sided exponential moment or
a priori square integrability is required. -/
noncomputable section
namespace Subthree.Marginal
open Ramsey Real MeasureTheory Filter Finset Poisson
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {X : Ω → ℝ} {a : Model Ω M} {j : Bool} {K t : ℝ}

def approx (t x : ℝ) := 2*φ (t*x)/t^2

lemma lower (x : ℝ) (ht : 0 < t) (hx : |t*x| ≤ 1) :
    x^2 - t*|x|^3 ≤ approx t x := by
  have hh := (abs_le.mp (Real.exp_bound hx (n := 3) (by decide))).1
  rw [abs_mul,abs_of_pos ht,mul_pow] at hh
  norm_num [sum_range_succ,Nat.factorial] at hh
  unfold approx φ
  apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
  linarith only [hh,mul_nonneg (pow_nonneg ht.le 3) (pow_nonneg (abs_nonneg x) 3)]

lemma approx_limit {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ n, 0 < u n) (x : ℝ) :
    ENNReal.ofReal (x^2) ≤ liminf (fun n => ENNReal.ofReal (approx (u n) x)) atTop := by
  have hv : Tendsto (fun n => |u n*x|) atTop (𝓝 0) := by
    simpa using (hu.mul_const x).abs
  have hc : Tendsto (fun n => x^2-u n*|x|^3) atTop (𝓝 (x^2)) := by
    simpa using (tendsto_const_nhds (x := x^2)).sub (hu.mul_const (|x|^3))
  apply (ENNReal.tendsto_ofReal hc).liminf_eq.ge.trans
  refine liminf_le_liminf ?_
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ENNReal.ofReal_mono (lower x (hp n) (le_of_lt hn))

lemma real_bound {f : Ω → ℝ} {z : ℝ} (hm : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hz : 0 ≤ z) (h : Bound μ f z) : Integrable f μ ∧ (∫ w, f w ∂μ) ≤ z := by
  have hp : 0 ≤ᵐ[μ] f := Eventually.of_forall hn
  have hi : Integrable f μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hz).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hp]
  exact h

lemma exp_bound [IsProbabilityMeasure μ] (hm : Measurable X) (hi : Integrable X μ)
    (he : (∫ w, X w ∂μ) = 0) (ht : 0 < t) (hk : |K*t^2| ≤ 1)
    (h : Bound μ (fun w => exp (t*X w)) (exp (K*t^2))) :
    Bound μ (fun w => approx t (X w)) (2*K+2*K^2*t^2) := by
  obtain ⟨hg,hh⟩ := real_bound (f := fun w => exp (t*X w)) (measurable_const.mul hm).exp
    (fun _ => (exp_pos _).le) (exp_pos _).le h
  have hc : Integrable (fun w => φ (t*X w)) μ :=
    (hg.sub (integrable_const 1)).sub (hi.const_mul t)
  have hw : Integrable (fun w => approx t (X w)) μ := (hc.const_mul 2).div_const _
  have hp : 0 ≤ᵐ[μ] (fun w => approx t (X w)) :=
    Eventually.of_forall fun _ => div_nonneg (mul_nonneg (by norm_num) (φ_nn _)) (sq_nonneg _)
  unfold Bound
  rw [← ofReal_integral_eq_lintegral_ofReal hw hp]
  apply ENNReal.ofReal_mono
  unfold approx φ
  have hb : Integrable (fun w => exp (t*X w)-1) μ := hg.sub (integrable_const 1)
  rw [integral_div,integral_const_mul,integral_sub hb (hi.const_mul t),
    integral_sub hg (integrable_const 1),integral_const_mul,he,integral_const]
  simp only [probReal_univ,one_smul,mul_zero,sub_zero]
  apply (div_le_iff₀ (by positivity : 0 < t^2)).mpr
  linarith only [hh,(abs_le.mp (abs_exp_sub_one_sub_id_le hk)).2]

theorem variance [IsProbabilityMeasure μ] (hm : Measurable X) (hi : Integrable X μ)
    (he : (∫ w, X w ∂μ) = 0) (hk : 0 ≤ K) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (h : ∀ᶠ n in atTop, Bound μ (fun w => exp (u n*X w)) (exp (K*(u n)^2))) :
    Integrable (fun w => (X w)^2) μ ∧ (∫ w, (X w)^2 ∂μ) ≤ 2*K := by
  have hv : Tendsto (fun n => |K*(u n)^2|) atTop (𝓝 0) := by
    simpa using ((hu.pow 2).const_mul K).abs
  have hc : Tendsto (fun n => 2*K+2*K^2*(u n)^2) atTop (𝓝 (2*K)) := by
    simpa using (tendsto_const_nhds (x := 2*K)).add ((hu.pow 2).const_mul (2*K^2))
  let F := fun (n : ℕ) w => ENNReal.ofReal (approx (u n) (X w))
  have mf (n : ℕ) : Measurable (F n) := by
    unfold F approx φ
    fun_prop
  apply real_bound (hm.pow_const 2) (fun _ => sq_nonneg _) (by positivity)
  apply (lintegral_mono (μ := μ) (fun w => approx_limit hu hp (X w))).trans
  apply (lintegral_liminf_le (μ := μ) (u := atTop) mf).trans
  apply le_trans _ (ENNReal.tendsto_ofReal hc).liminf_eq.le
  refine liminf_le_liminf ?_
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one),h] with n hn h₁
  exact exp_bound hm hi he (hp n) (le_of_lt hn) h₁

end Subthree.Marginal
