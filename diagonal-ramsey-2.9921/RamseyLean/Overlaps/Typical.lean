module

public import Overlaps.Tilt

/-! Quantitative agreement of the original and reweighted row means. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Real Set

/-- A first-moment estimate using only the sign of the mean. -/
lemma abs_trunc {n : ℕ} (hn : 0 < n) (x : ℝ) {d : ℝ} (hd : 1/2 ≤ d) :
    |x| + x ≤ 4 * truncPower n (d*x) := by
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, neg_add_cancel]
    exact mul_nonneg (by norm_num) (truncPower_nonneg _ _)
  have hd' : 0 ≤ d := by linarith
  have h : 0 ≤ d*x/(n:ℝ) := by positivity
  have a := one_add_mul_le_pow (show -2 ≤ d*x/(n:ℝ) by linarith) n
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at a
  rw [truncPower, max_eq_left (by linarith : 0 ≤ 1+d*x/(n:ℝ)), abs_of_nonneg hx]
  linarith [mul_le_mul_of_nonneg_right hd hx]

namespace Weights
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : Weights ι) (ν γ : Weights κ)
    (H : ι → κ → ℝ)

/-- The absolute covariance is O(1/n) at bounded tilted first moments. -/
lemma covariance_bound {n : ℕ} (hn : 0 < n) {p β : ℝ} (hp : 0 ≤ p) (hb : 0 < β)
    (d : ι → ι → ℝ) (hd : ∀ i v, 1/2 ≤ d i v) {C : ℝ}
    (hc : μ.avg (fun i v => truncPower n (d i v * ν.overlap H n p β i v)) ≤ C) :
    μ.avg (fun i v => |ν.cov H i v|) ≤ 4*C*(β*(p+2*β))/(n:ℝ) := by
  have h := μ.avg_mono fun i v => abs_trunc hn (ν.overlap H n p β i v) (hd i v)
  rw [avg_add, avg_scale] at h
  have he : μ.avg (fun i v => |ν.overlap H n p β i v|) ≤ 4*C := by
    linarith only [h,hc,(ν.overlap_gram H n hp hb).avg_nonneg μ]
  have hpos : 0 < (n:ℝ)/(β*(p+2*β)) := by positivity
  simp only [overlap, abs_mul, abs_of_pos hpos] at he
  rw [avg_scale, ← le_div_iff₀' hpos] at he
  rwa [div_div_eq_mul_div] at he

/-- Signed test function used to turn covariance into a mean discrepancy. -/
def test (σ : ι → ℝ) (y : κ) :=
  μ.mean (fun i => σ i * (H i y - ν.mean (H i)))

lemma test_second (σ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 1) :
    ν.mean (fun y => (μ.test ν H σ y)^2) ≤ μ.avg (fun i v => |ν.cov H i v|) := by
  let f := fun i y => σ i * (H i y - ν.mean (H i))
  have e : ∀ y, (μ.test ν H σ y)^2 =
      μ.mean (fun i => μ.mean (fun v => f i y * f v y)) := by
    intro y
    simp only [mean_scale, mean_right, test, f, sq]
  simp_rw [e]
  rw [mean_comm, avg_rows]
  apply mean_mono
  intro i
  rw [mean_comm]
  apply mean_mono
  intro v
  have h : ν.mean (fun y => f i y * f v y) = (σ i * σ v) * ν.cov H i v := by
    unfold f cov
    rw [← mean_scale]
    congr 1
    funext y
    ring
  rw [h]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hσ i)).trans (hσ v))

lemma test_le_one (σ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (hH : ∀ i y, H i y ∈ Icc (0:ℝ) 1)
    (y : κ) : μ.test ν H σ y ≤ 1 := by
  apply mean_le
  intro i
  apply (le_abs_self _).trans
  rw [abs_mul]
  have hi : |H i y - ν.mean (H i)| ≤ 1 := by
    have hm := ν.mean_nonneg (f := H i) (fun z => (hH i z).1)
    have hu := ν.mean_le (f := H i) (fun z => (hH i z).2)
    exact abs_le.mpr ⟨by linarith [(hH i y).1], by linarith [(hH i y).2]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) (hσ i)).trans hi

/-- The subset estimate used to transfer small exceptional sets. -/
def Dominates : Prop := ∀ (E : κ → Prop) [DecidablePred E],
    γ.mean (fun y => if E y then 1 else 0) ≤ 2 * √(ν.mean (fun y => if E y then 1 else 0))

lemma small_test (hd : ν.Dominates γ) (f : κ → ℝ) (hf : ∀ y, f y ≤ 1)
    {t : ℝ} (ht : 0 < t) (hc : ν.mean (fun y => (f y)^2) ≤ t^4) :
    γ.mean f ≤ 3*t := by
  have hb : ∀ y, t^2 * (if t < f y then (1:ℝ) else 0) ≤ (f y)^2 := by
    intro y
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_left₀ ht.le h.le _
    · rw [mul_zero]
      exact sq_nonneg _
  have h := (ν.mean_mono hb).trans hc
  rw [mean_scale, show t^4 = t^2*t^2 by ring] at h
  have hν := le_of_mul_le_mul_left h (by positivity : 0 < t^2)
  have hγ := (hd (fun y => t < f y)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hν) (by norm_num))
  rw [Real.sqrt_sq ht.le] at hγ
  have hu : ∀ y, f y ≤ t + (if t < f y then (1:ℝ) else 0) := by
    intro y
    split <;> linarith [hf y]
  have h' := γ.mean_mono hu
  rw [mean_add, mean_const] at h'
  linarith only [h',hγ]

/-- A quantitative typicality estimate. Both the row set and the
underlying vertex set may change as the exponent grows. -/
theorem mean_agreement (hH : ∀ i y, H i y ∈ Icc (0:ℝ) 1) (hd : ν.Dominates γ)
    {t : ℝ} (ht : 0 < t) (hc : μ.avg (fun i v => |ν.cov H i v|) ≤ t^4) :
    μ.mean (fun i => |γ.mean (H i) - ν.mean (H i)|) ≤ 3*t := by
  let σ := fun i => if ν.mean (H i) ≤ γ.mean (H i) then (1:ℝ) else -1
  have hs : ∀ i, |σ i| ≤ 1 := by intro i; unfold σ; split <;> simp
  have he : γ.mean (μ.test ν H σ) = μ.mean (fun i => |γ.mean (H i) - ν.mean (H i)|) := by
    unfold test
    rw [mean_comm]
    congr 1
    funext i
    rw [mean_scale, mean_sub, mean_const]
    unfold σ
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    · rename_i h
      rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  rw [← he]
  exact ν.small_test γ hd _ (μ.test_le_one ν H σ hs hH) ht
    ((μ.test_second ν H σ hs).trans hc)

theorem atypical_mass (hH : ∀ i y, H i y ∈ Icc (0:ℝ) 1) (hd : ν.Dominates γ)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hc : μ.avg (fun i v => |ν.cov H i v|) ≤ t^4) :
    μ.mean (fun i => if |γ.mean (H i) - ν.mean (H i)| ≤ a then 0 else 1) ≤ 3*t/a := by
  rw [le_div_iff₀' ha, ← mean_scale]
  apply le_trans _ (μ.mean_agreement ν γ H hH hd ht hc)
  apply mean_mono
  intro i
  split
  · rw [mul_zero]
    exact abs_nonneg _
  · rename_i h
    rw [mul_one]
    exact (lt_of_not_ge h).le

end Weights
end Overlaps
