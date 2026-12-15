import Subthree.OverlapMoments

/-! An exponential moment from an exponential tail for an arbitrary
finite law. Truncating at powers of two avoids a measure conversion. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology

namespace Weighted
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {μ : Weights W} {ν : Weights V} {ρ : Weights U}
  {L : W → V → ℝ} {M : V → U → ℝ} {b d s : ℝ}

variable {A c : ℝ} {f : W → ℝ}

def above (μ : Weights W) (f : W → ℝ) (t : ℝ) :=
  μ.mean (fun i => if t < f i then 1 else 0)

lemma step (μ : Weights W) (f : W → ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    μ.mean (fun i => min (f i) (2*t)) ≤ μ.mean (fun i => min (f i) t) + t * above μ f t := by
  rw [above,← Weights.mean_scale,← Weights.mean_add]
  apply μ.mean_mono
  intro i
  split
  · rename_i h
    rw [min_eq_right h.le,mul_one,← two_mul]
    exact min_le_right _ _
  rename_i h
  rw [min_eq_left (not_lt.mp h),mul_zero,add_zero]
  exact min_le_left _ _

lemma capped (h : ∀ t : ℝ, 1 ≤ t → above μ f t ≤ A/t^2) (m : ℕ) :
    μ.mean (fun i => min (f i) (2^m)) + 2*A/2^m ≤ 1+2*A := by
  induction m with
  | zero =>
    rw [pow_zero,div_one]
    exact add_le_add_left (μ.mean_le (fun _ => min_le_right _ _)) _
  | succ m ih =>
    have hp : 0 < (2:ℝ)^m := by positivity
    rw [pow_succ']
    apply le_trans (add_le_add_left ((step μ f hp.le).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (h _ (one_le_pow₀ (by norm_num))) hp.le) _)) _)
    apply le_trans _ ih
    exact le_of_eq (by field_simp; ring)

lemma square_tail (h : ∀ t : ℝ, 1 ≤ t → above μ f t ≤ A/t^2) :
    μ.mean f ≤ 1+2*A := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ i, f i ≤ 2^m := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (f i))
  obtain ⟨m,hm⟩ := he.exists
  have ha : 0 ≤ A := by
    have hh := h 1 le_rfl
    rw [one_pow,div_one] at hh
    exact le_trans (μ.mean_nonneg (by intro i; split <;> norm_num)) hh
  have hu := capped h m
  simp_rw [fun i => min_eq_left (hm i)] at hu
  exact (le_add_of_nonneg_right (by positivity)).trans hu

theorem from_tail (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t → above μ f t ≤ A*exp (-(c*t))) :
    μ.mean (fun i => exp ((c/2)*f i)) ≤ 1+2*A := by
  apply square_tail
  intro z hz
  have hp := zero_lt_one.trans_le hz
  have hq : 0 < c/2 := by positivity
  have he (i : W) : z < exp (c/2 * f i) ↔ log z / (c/2) < f i := by
    rw [div_lt_iff₀' hq,Real.log_lt_iff_lt_exp hp]
  have ht := h (log z / (c/2)) (div_nonneg (log_nonneg hz) hq.le)
  rw [show c*(log z/(c/2)) = log z + log z by field_simp; ring,
    exp_neg,exp_add,exp_log hp,← div_eq_mul_inv,← pow_two] at ht
  simpa only [above,he] using ht

end Weighted
end Subthree
