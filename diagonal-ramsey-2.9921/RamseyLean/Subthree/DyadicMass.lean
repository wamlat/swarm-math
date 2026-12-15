import Subthree.LabelThreshold

/-! Sum over the thresholds δ, δ/2, ... until the lower cutoff.
The finite induction also covers an empty last interval. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

variable [Fintype I] [Fintype J] {M : I → J → ℝ} {ω δ B : ℝ}

def shell (ω δ x : ℝ) := if ω ≤ x ∧ x ≤ δ then x^2 else 0

def medium (M : I → J → ℝ) (ω δ : ℝ) := ∑ l, ∑ q, shell ω δ (M l q)

lemma shell_step (ω x : ℝ) (hd : 0 < δ) :
    shell ω δ x ≤ shell ω (δ/2) x + δ * level (max ω (δ/2)) x := by
  have hn : 0 ≤ level (max ω (δ/2)) x := by
    unfold level
    split
    · rename_i h
      exact le_trans (by positivity) ((le_max_right _ _).trans h)
    exact le_rfl
  unfold shell
  split
  · rename_i h
    split
    · exact le_add_of_nonneg_right (mul_nonneg hd.le hn)
    rename_i hs
    have hl : δ/2 < x := lt_of_not_ge fun hu => hs ⟨h.1,hu⟩
    rw [level,ite_eq_left (max_le h.1 hl.le),zero_add,pow_two]
    exact mul_le_mul_of_nonneg_right h.2 (by linarith)
  split <;> positivity

lemma medium_step (M : I → J → ℝ) (ω : ℝ) (hd : 0 < δ) :
    medium M ω δ ≤ medium M ω (δ/2) + δ*∑ l, mass M (max ω (δ/2)) l := by
  simp only [medium,mass,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => shell_step _ _ hd

lemma ell_half (hd : 0 < δ) : ell (δ/2) ≤ ell δ + 1 := by
  unfold ell
  rw [log_div hd.ne' (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma ell_anti {u v : ℝ} (hu : 0 < u) (h : u ≤ v) : ell v ≤ ell u :=
  sub_le_sub_left (log_le_log hu h) _

theorem dyadic (hp : 0 < ω) (hu : ω ≤ 1) (hb : 0 ≤ B)
    (h : ∀ v : ℝ, ω ≤ v → v ≤ 1 → ∑ l, mass M v l ≤ B * ell v)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    medium M ω δ ≤ 2*B*δ*(2 + ell δ) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (δ/ω))).exists
  have hi : δ < 2^j*ω := (div_lt_iff₀ hp).mp hj
  clear hj
  induction j generalizing δ with
  | zero =>
    rw [pow_zero,one_mul] at hi
    have he (x : ℝ) : shell ω δ x = 0 :=
      ite_eq_right fun hx => hi.not_ge (hx.1.trans hx.2)
    simp only [medium,he,sum_const_zero]
    have hl := zero_lt_one.trans_le (one_ell hd hd')
    positivity
  | succ j ih =>
    have hl : δ/2 ≤ 1 := by linarith
    have ht : δ/2 < 2^j*ω := by rw [pow_succ] at hi; linarith only [hi]
    have hq : 0 < δ/2 := by positivity
    have he := (h _ (le_max_left ω (δ/2)) (max_le hu hl)).trans
      (mul_le_mul_of_nonneg_left (ell_anti hq (le_max_right _ _)) hb)
    apply (medium_step M ω hd).trans
    apply (add_le_add (ih hq hl ht) (mul_le_mul_of_nonneg_left he hd.le)).trans
    linarith only [mul_le_mul_of_nonneg_left (ell_half hd) (mul_nonneg hb hd.le)]


variable [DecidableEq I] [DecidableEq J]

theorem Family.intermediate (hf : Family μ f n k C) (hh : Family μ h n m D)
    (hp : 0 < ω) (hs : shortCost n C D < n*ω) (ho : ω ≤ δ) (hu : δ ≤ 1) :
    medium (joint μ n f h) ω δ / (n:ℝ)^2 ≤
      6 * jointCost k C D * δ * ell δ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  have he := (rates hf.constant hh.constant).2.2.2.2
  have hb : 0 < jointCost k C D := by unfold jointCost; positivity
  have hd := hp.trans_le ho
  let B := (n:ℝ)^2 * jointCost k C D
  have hB : 0 < B := by unfold B; positivity
  have hm (v : ℝ) (hv : ω ≤ v) (hv' : v ≤ 1) :
      ∑ l, mass (joint μ n f h) v l ≤ B * ell v :=
    hf.total_mass hh (hp.trans_le hv) hv'
      (hs.trans_le (mul_le_mul_of_nonneg_left hv hn.le))
  rw [div_le_iff₀ (sq_pos_of_pos hn)]
  apply (dyadic hp (ho.trans hu) hB.le hm hd hu).trans
  have hl := mul_le_mul_of_nonneg_left (one_ell hd hu) (mul_pos hB hd).le
  unfold B at *
  linarith only [hl]

end Labels
end Subthree
