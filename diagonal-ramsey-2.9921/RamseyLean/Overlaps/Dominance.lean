module

public import Overlaps.Shifts
public import Overlaps.Typical
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A tangent argument for the reweighted probability measure.
Jensen and Bernoulli provide the affine minorant directly. -/

@[expose] public section
noncomputable section
namespace Overlaps.Weights
open Real Filter Topology Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : Weights ι) (ν γ : Weights κ)

/-- Affine lower bound at the original rows, including the positive parts. -/
lemma tangent_rows {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : 1 ≤ (n:ℝ)*r) (b : ι → ℝ) :
    1 + (n:ℝ)*r*μ.mean b ≤ (μ.mean (fun i => (max (1+b i) 0)^n)) ^ r := by
  let z := fun i => max (1 + b i) 0
  have hz : 0 ≤ μ.mean z := μ.mean_nonneg fun i => le_max_right _ _
  have hJ : (μ.mean z)^n ≤ μ.mean (fun i => (z i)^n) :=
    (convexOn_pow (𝕜 := ℝ) n).map_sum_le (w := μ.mass) (p := z)
      (fun i _ => μ.nonneg i) μ.total (fun i _ => le_max_right _ _)
  have hl : 1 + μ.mean b ≤ μ.mean z := by
    have h := μ.mean_mono fun i => le_max_left (1+b i) 0
    rw [mean_add,mean_const] at h
    exact h
  have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ μ.mean z - 1 by linarith) hn
  rw [add_sub_cancel, rpow_natCast_mul hz] at hb
  apply le_trans _ (rpow_le_rpow (pow_nonneg hz n) hJ hr)
  apply le_trans _ hb
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hl]) (by linarith)) _

def penalty (p : ℝ) (f : κ → ℝ) (t : ℝ) :=
  (γ.mean (fun y => (1 + t*f y)^p)) ^ (1/(2*p))

lemma penalty_deriv {p : ℝ} (hp : 0 < p) (f : κ → ℝ) :
    HasDerivAt (γ.penalty p f) (γ.mean f / 2) 0 := by
  have h : ∀ y, HasDerivAt (fun t : ℝ => (1 + t*f y)^p) (p*f y) 0 := by
    intro y
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (f y)).const_add 1).rpow_const
      (p := p) (Or.inl (by simp))
    simpa [mul_comm] using h
  have hm := γ.deriv_mean (f := fun y (t:ℝ) => (1+t*f y)^p) h
  have hd := hm.rpow_const (p := 1/(2*p)) (Or.inl (by simp [mean_const]))
  simp only [zero_mul, add_zero, one_rpow, mean_const, mul_one, mean_scale] at hd
  convert hd using 1
  · rfl
  field_simp

/-- Normalized comparison at a maximum, along all changes of density.
Here p is the norm exponent 1+ξ, r is w/(2d), and W describes each
row's linear response relative to its current positive excess. -/
def MeasureMaximum (n : ℕ) (r p : ℝ) (W : ι → κ → ℝ) : Prop :=
  ∀ f : κ → ℝ, ν.mean f = 0 → ∀ t : ℝ, (∀ y, 0 ≤ 1 + t*f y) →
    (μ.mean (fun i => (max (1 + t * (∑ y, W i y * f y)) 0)^n)) ^ r ≤ γ.penalty p f t

lemma tangent_density {n : ℕ} {r p : ℝ} {W : ι → κ → ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hn : 1 ≤ (n:ℝ)*r) (hmax : μ.MeasureMaximum ν γ n r p W)
    (T : κ → ℝ) (hT : ∀ y, 0 ≤ T y) (ht : ν.mean T = 1) :
    (1 + γ.mean T)/2 ≤ (γ.mean (fun y => (T y)^p)) ^ (1/(2*p)) := by
  let f := fun y => T y - 1
  have hf : ν.mean f = 0 := by unfold f; rw [mean_sub, mean_const, ht, sub_self]
  let b := fun i => ∑ y, W i y * f y
  let a := (n:ℝ)*r*μ.mean b
  have h : ∀ t : ℝ, (∀ y, 0 ≤ 1 + t*f y) → 1 + t*a ≤ γ.penalty p f t := by
    intro t hpos
    apply le_trans _ (hmax f hf t hpos)
    have h := μ.tangent_rows hr hn (fun i => t*b i)
    rw [mean_scale, mul_left_comm ((n:ℝ)*r) t] at h
    exact h
  have hloc : IsLocalMin (fun t => γ.penalty p f t - (1 + t*a)) 0 := by
    have hp' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, 0 ≤ 1 + t*f y := by
      apply eventually_all.mpr
      intro y
      exact (show ContinuousAt (fun t : ℝ => 1 + t*f y) 0 by fun_prop).eventually
        (le_mem_nhds (by simp : (0:ℝ) < 1 + 0*f y))
    change ∀ᶠ t in 𝓝 (0:ℝ), γ.penalty p f 0 - (1+0*a) ≤ γ.penalty p f t - (1+t*a)
    filter_upwards [hp'] with t hpos
    have hz : γ.penalty p f 0 = 1 := by simp [penalty, mean_const]
    rw [hz, zero_mul, add_zero, sub_self]
    exact sub_nonneg.mpr (h t hpos)
  have hd := hloc.hasDerivAt_eq_zero ((γ.penalty_deriv hp f).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1))
  have h1 := h 1 (by intro y; simpa [f] using hT y)
  have ha : γ.mean f = γ.mean T - 1 := by unfold f; rw [mean_sub,mean_const]
  rw [ha] at hd
  simp only [penalty,f,one_mul,add_sub_cancel] at h1
  linarith only [hd,h1]

lemma mean_of_support {g : κ → ℝ} (hg : ∀ y, 0 ≤ g y)
    (hsupp : ∀ y, ν.mass y = 0 → γ.mass y = 0) (h : ν.mean g = 0) : γ.mean g = 0 := by
  have h0 := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun y _ => mul_nonneg (ν.nonneg y) (hg y))).mp h
  apply sum_eq_zero
  intro y hy
  rcases mul_eq_zero.mp (h0 y hy) with e | e
  · rw [hsupp y e, zero_mul]
  · rw [e, mul_zero]

/-- The required comparison on every subset, with no lower bound on
the mass of an atom. -/
theorem dominates_of_maximum {n : ℕ} {r p : ℝ} {W : ι → κ → ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hn : 1 ≤ (n:ℝ)*r) (hsupp : ∀ y, ν.mass y = 0 → γ.mass y = 0)
    (hmax : μ.MeasureMaximum ν γ n r p W) : ν.Dominates γ := by
  intro E inst
  let g := fun y => if E y then (1:ℝ) else 0
  have hg : ∀ y, 0 ≤ g y := by intro y; unfold g; split <;> norm_num
  have hg' : ∀ y, g y ≤ 1 := by intro y; unfold g; split <;> norm_num
  let a := ν.mean g
  rcases (ν.mean_nonneg hg).eq_or_lt with h | h
  · rw [ν.mean_of_support γ hg hsupp h.symm]
    positivity
  change 0 < a at h
  let T := fun y => a⁻¹ * g y
  have hT : ∀ y, 0 ≤ T y := fun y => mul_nonneg (inv_nonneg.mpr h.le) (hg y)
  have ht : ν.mean T = 1 := by
    unfold T
    rw [mean_scale]
    exact inv_mul_cancel₀ h.ne'
  have h1 := μ.tangent_density ν γ hp hr hn hmax T hT ht
  have h2 : γ.mean (fun y => (T y)^p) ≤ (a⁻¹)^p := by
    apply mean_le
    intro y
    exact Real.rpow_le_rpow (hT y) (mul_le_of_le_one_right (inv_nonneg.mpr h.le) (hg' y)) hp.le
  have h3 := h1.trans (Real.rpow_le_rpow
    (γ.mean_nonneg (fun y => Real.rpow_nonneg (hT y) p)) h2 (by positivity))
  rw [← Real.rpow_mul (by positivity), show p * (1/(2*p)) = 1/2 by field_simp,
      Real.inv_rpow h.le, ← Real.sqrt_eq_rpow] at h3
  have h4 : γ.mean T = a⁻¹ * γ.mean g := γ.mean_scale _ _
  rw [h4] at h3
  have h5 : a⁻¹ * γ.mean g ≤ 2 * (√a)⁻¹ := by linarith
  rw [inv_mul_le_iff₀ h, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv] at h5
  have he : a / √a = √a := (div_eq_iff (Real.sqrt_pos.mpr h).ne').mpr
    (Real.mul_self_sqrt h.le).symm
  rw [he, mul_comm] at h5
  exact h5

end Overlaps.Weights
