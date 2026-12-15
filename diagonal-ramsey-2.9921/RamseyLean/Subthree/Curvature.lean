import Subthree.Variation

/-! The Hessian of the normalized power mean on a finite probability
space. Only a neighbourhood of the constant-one density is needed. -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Filter Topology Set

lemma second_local {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (g x) x)
    (hg : HasDerivAt g a 0) (hm : IsLocalMax f 0) : a ≤ 0 := by
  have h₀ := hf.self_of_nhds
  have hz := hm.hasDerivAt_eq_zero h₀
  by_contra! ha
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < _root_.slope g 0 x :=
    ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE _)).eventually
      (lt_mem_nhds ha)
  obtain ⟨u,hu,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hs.and (hf.filter_mono nhdsWithin_le_nhds))
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ f 0 :=
    (show ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hmax⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 u from Ioo_mem_nhdsGT hu).and hl).exists
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt f (g y) y := by
    rcases hy.1.eq_or_lt with rfl|h
    · exact h₀
    · exact (hpos ⟨h,hy.2.trans_lt hx.2⟩).2
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hx.1
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
  have hs' : 0 < _root_.slope g 0 c := (hpos ⟨hc.1,hc.2.trans hx.2⟩).1
  rw [slope_def_field,hz,sub_zero,sub_zero] at hs'
  rw [(hd _ (Ioo_subset_Icc_self hc)).deriv,sub_zero] at he
  have hg' : 0 < g c := by simpa using (lt_div_iff₀ hc.1).mp hs'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax) hx.1.le)) (he ▸ hg')

variable {V : Type} [Fintype V] (μ : Weights V) (q : ℝ) (f : V → ℝ)
def moment (t : ℝ) := μ.mean (fun y => (1+t*f y)^q)
def prime (t : ℝ) := μ.mean (fun y => q*(1+t*f y)^(q-1)*f y)
def pathPrime (t : ℝ) := (1/q)*(moment μ q f t)^(1/q-1)*prime μ q f t
def variance (f : V → ℝ) := μ.mean (fun i => (f i)^2) - (μ.mean f)^2

lemma nearby (f : V → ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1+t*f i := by
  apply eventually_all.mpr
  intro i
  exact (show ContinuousAt (fun t : ℝ => 1 + t*f i) 0 by fun_prop).eventually
    (lt_mem_nhds (by simp : (0:ℝ) < 1 + 0*f i))

lemma moment_deriv {t : ℝ} (h : ∀ i, 0 < 1+t*f i) :
    HasDerivAt (moment μ q f) (prime μ q f t) t := by
  apply μ.deriv_mean (f := fun i x => (1+x*f i)^q)
  intro i
  simpa only [one_mul,mul_assoc,mul_comm,mul_left_comm] using
    (((hasDerivAt_id' t).mul_const (f i)).const_add 1).rpow_const
      (p := q) (Or.inl (h i).ne')

lemma moment_zero : moment μ q f 0 = 1 := by simp [moment,Weights.mean_const]
lemma prime_zero : prime μ q f 0 = q*μ.mean f := by simp [prime,Weights.mean_scale]

lemma path_deriv : ∀ᶠ x in 𝓝 (0:ℝ),
    HasDerivAt (normPath μ q f) (pathPrime μ q f x) x := by
  have hp := (moment_deriv μ q f (t := 0) (by simp)).continuousAt.eventually
    (lt_mem_nhds (by rw [moment_zero]; norm_num : 0 < moment μ q f 0))
  filter_upwards [hp,nearby f] with t ht hh
  unfold normPath pathPrime
  simpa only [moment,mul_assoc,mul_comm,mul_left_comm] using
    (moment_deriv μ q f hh).rpow_const (p := 1/q) (Or.inl ht.ne')

lemma path_second (hq : 0 < q) :
    HasDerivAt (pathPrime μ q f) ((q-1)*variance μ f) 0 := by
  have hp : HasDerivAt (prime μ q f) (q*(q-1)*μ.mean (fun i => (f i)^2)) 0 := by
    rw [← Weights.mean_scale]
    apply μ.deriv_mean (f := fun i x => q*(1+x*f i)^(q-1)*f i)
    intro i
    have hd := (((((hasDerivAt_id' (0:ℝ)).mul_const (f i)).const_add 1).rpow_const
      (p := q-1) (Or.inl (by simp))).const_mul q).mul_const (f i)
    convert hd using 1
    simp
    ring
  have hm := moment_deriv μ q f (t := 0) (by simp)
  have he := ((hm.rpow_const (p := 1/q-1)
    (Or.inl (by rw [moment_zero];norm_num))).const_mul (1/q)).mul hp
  simp only [moment_zero,prime_zero,one_rpow] at he
  convert he using 1
  · rfl
  unfold variance
  field_simp
  ring

end Subthree.Variation
