module

public import Overlaps.Averages

/-! Shift concentration from local maximality, with both derivative tests. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Filter Topology Finset Set

/-- The second derivative at an interior maximum is nonpositive. -/
lemma second_test {f g : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : HasDerivAt g a 0) (hm : IsLocalMax f 0) : a ≤ 0 := by
  have h0 := hm.hasDerivAt_eq_zero (hf 0)
  by_contra! ha
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < slope g 0 x :=
    ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE _)).eventually
      (lt_mem_nhds ha)
  obtain ⟨u,hu,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ f 0 :=
    (show ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hmax⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 u from Ioo_mem_nhdsGT hu).and hl).exists
  have hd : Differentiable ℝ f := fun z => (hf z).differentiableAt
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hx.1 hd.continuous.continuousOn hd.differentiableOn
  have hs' : 0 < slope g 0 c := hpos ⟨hc.1,hc.2.trans hx.2⟩
  rw [slope_def_field,h0,sub_zero,sub_zero] at hs'
  rw [(hf c).deriv,sub_zero] at he
  have hg' : 0 < g c := by simpa using (lt_div_iff₀ hc.1).mp hs'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax) hx.1.le)) (he ▸ hg')

namespace Shift

def base (r x : ℝ) := (1+x)*(1-r*x)

def first (n : ℕ) (r x : ℝ) := (n:ℝ)*(base r x)^(n-1)*(1-r-2*r*x)

lemma base_deriv (r x : ℝ) : HasDerivAt (base r) (1-r-2*r*x) x := by
  have h := hasDerivAt_id' x
  convert (h.const_add 1).mul ((h.const_mul r).const_sub 1) using 1
  · rfl
  ring

lemma first_deriv (n : ℕ) (r x : ℝ) :
    HasDerivAt (fun y => (base r y)^n) (first n r x) x :=
  (base_deriv r x).pow n

lemma second_deriv {n : ℕ} (hn : 1 < n) (r : ℝ) :
    HasDerivAt (first n r) ((n:ℝ)*(((n:ℝ)-1)*(r-1)^2 - 2*r)) 0 := by
  have h := (((base_deriv r 0).pow (n-1)).const_mul (n:ℝ)).mul
    (((hasDerivAt_id' (0:ℝ)).const_mul (2*r)).const_sub (1-r))
  convert h using 1
  · rfl
  simp only [Pi.pow_apply, base, add_zero, mul_zero, sub_zero, one_mul, one_pow,
    Nat.cast_sub (le_of_lt hn), Nat.cast_one]
  ring

end Shift

namespace Weights
open Shift
variable {ι : Type*} [Fintype ι] (μ : Weights ι)

lemma deriv_mean {f : ι → ℝ → ℝ} {g : ι → ℝ} {x : ℝ} (hf : ∀ i, HasDerivAt (f i) (g i) x) :
    HasDerivAt (fun y => μ.mean (fun i => f i y)) (μ.mean g) x := by
  exact HasDerivAt.fun_sum (A := fun i y => μ.mass i * f i y)
    (fun i _ => (hf i).const_mul (μ.mass i))

/-- The ratio of a positive row weight after replacing β by β(1+x)
is the nth power of the positive part of (1+x)(1-rᵢx). -/
theorem shift_concentration (r : ι → ℝ) {n : ℕ} (hn : 1 < n)
    (hmax : ∀ᶠ x in 𝓝 (0:ℝ), μ.mean (fun i => (max (base (r i) x) 0)^n) ≤ 1) :
    μ.mean r = 1 ∧ μ.mean (fun i => (r i - 1)^2) ≤ 2 / ((n:ℝ)-1) := by
  let F := fun x : ℝ => μ.mean (fun i => (base (r i) x)^n)
  let G := fun x : ℝ => μ.mean (fun i => first n (r i) x)
  have hf : ∀ x, HasDerivAt F (G x) x := fun x =>
    μ.deriv_mean (f := fun i y => (base (r i) y)^n) (fun i => first_deriv n (r i) x)
  have hpos : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, 0 < base (r i) x := by
    apply eventually_all.mpr
    intro i
    exact (base_deriv (r i) 0).continuousAt.eventually
      (lt_mem_nhds (by simp [base] : 0 < base (r i) 0))
  have hm : IsLocalMax F 0 := by
    change ∀ᶠ x in 𝓝 (0:ℝ), F x ≤ F 0
    filter_upwards [hmax,hpos] with x hx hp
    have h0 : F 0 = 1 := by simp [F, base, μ.mean_const]
    rw [h0]
    simpa only [max_eq_left (hp _).le] using hx
  have h1 := hm.hasDerivAt_eq_zero (hf 0)
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hr : μ.mean r = 1 := by
    simp only [G, first, base, mul_zero, sub_zero, add_zero, one_pow, mul_one] at h1
    rw [mean_scale, mean_sub, mean_const] at h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by linarith))).symm
  have hg := μ.deriv_mean (f := fun i => first n (r i)) (fun i => second_deriv hn (r i))
  have ha := second_test hf hg hm
  rw [mean_scale, mean_sub, mean_scale, mean_scale, hr] at ha
  have hb := nonpos_of_mul_nonpos_right ha (by linarith : 0 < (n:ℝ))
  refine ⟨hr, (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr ?_⟩
  linarith only [hb]

/-- A maximum of the actual positive-part row sum supplies the hypothesis
of shift_concentration. The weights A absorb all the other factors. Rows
with zero mass need no assumptions on their excess. -/
theorem maximal_shift (A Δ : ι → ℝ) {β S : ℝ} {n : ℕ} (hn : 1 < n)
    (hb : 0 < β) (hb' : β < 1) (hs : 0 < S) (ha : ∀ i, 0 ≤ A i)
    (hmass : ∀ i, μ.mass i * S = A i * (β * max (Δ i) 0)^n)
    (hmax : ∀ b ∈ Icc (0:ℝ) 1, (∑ i, A i * (b * max (Δ i + β - b) 0)^n) ≤ S) :
    μ.mean (fun i => β / Δ i) = 1 ∧
      μ.mean (fun i => (β / Δ i - 1)^2) ≤ 2 / ((n:ℝ)-1) := by
  apply μ.shift_concentration _ hn
  have he : ∀ᶠ x in 𝓝 (0:ℝ), β*(1+x) ∈ Icc (0:ℝ) 1 :=
    (show ContinuousAt (fun x : ℝ => β*(1+x)) 0 by fun_prop).eventually
      (Icc_mem_nhds (by simpa using hb) (by simpa using hb'))
  filter_upwards [he] with x hx
  apply le_of_mul_le_mul_right _ hs
  rw [one_mul, mean, sum_mul]
  apply le_trans _ (hmax _ hx)
  apply sum_le_sum
  intro i _
  rw [mul_right_comm (μ.mass i), hmass, mul_assoc, ← mul_pow]
  rcases le_or_gt (Δ i) 0 with hi | hi
  · rw [max_eq_right hi, mul_zero, zero_mul, zero_pow (by omega : n ≠ 0), mul_zero]
    exact mul_nonneg (ha i) (pow_nonneg (mul_nonneg hx.1 (le_max_right _ _)) n)
  · rw [max_eq_left hi.le, mul_max_of_nonneg _ _ (mul_pos hb hi).le, mul_zero,
      mul_max_of_nonneg _ _ hx.1, mul_zero]
    have a : β * Δ i * base (β / Δ i) x = β * (1+x) * (Δ i + β - β*(1+x)) := by
      unfold base
      field_simp
      ring
    rw [a]

end Weights
end Overlaps
