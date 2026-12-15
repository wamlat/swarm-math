import Subthree.MaskedNegative

/-! Track the powers of n in the restricted estimates. A subpolynomial factor can be absorbed at any strict exponent. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def Degree (f : ℕ → ℝ) (a : ℝ) :=
  ∀ p : ℝ, a < p → Tendsto (fun n : ℕ => f n / (n:ℝ)^p) atTop (𝓝 0)

lemma Slow.degree (hf : Slow f) : Degree f 0 := hf

lemma Degree.const (c : ℝ) : Degree (fun _ => c) 0 := Slow.constant c

lemma Degree.weaken (hf : Degree f a) (h : a ≤ b) : Degree f b :=
  fun p hp => hf p (h.trans_lt hp)

lemma Degree.add (hf : Degree f a) (hg : Degree g a) : Degree (fun n => f n + g n) a := by
  intro p hp
  simpa only [add_div,add_zero] using (hf p hp).add (hg p hp)

lemma Degree.mul (hf : Degree f a) (hg : Degree g b) : Degree (fun n => f n*g n) (a+b) := by
  intro p hp
  let t := (p-(a+b))/2
  have ht : 0 < t := half_pos (sub_pos.mpr hp)
  have h := (hf (a+t) (lt_add_of_pos_right _ ht)).mul (hg (b+t) (lt_add_of_pos_right _ ht))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_mul_div_comm,← Real.rpow_add hn',show a+t+(b+t)=p by unfold t; ring]

lemma Degree.left (hf : Degree f a) (hg : Slow g) : Degree (fun n => g n*f n) a := by
  simpa only [zero_add] using hg.degree.mul hf

lemma Degree.right (hf : Degree f a) (hg : Slow g) : Degree (fun n => f n*g n) a := by
  simpa only [add_zero] using hf.mul hg.degree


end Rates

end Subthree
