module

public import Overlaps.Measure

/-! Cost of changing a two-valued indicator. The limiting relative
entropy includes the endpoint θ = 1. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cost
open Real Filter Topology

def high (m θ : ℝ) := 1-θ+θ/m

/-- The success probability a can differ from the centering probability m. -/
def moment (a m θ ξ : ℝ) :=
  a * high m θ ^ (1+ξ) + (1-a) * (1-θ) ^ (1+ξ)

def entropy (p θ : ℝ) :=
  p * (high p θ * log (high p θ)) + (1-p) * ((1-θ) * log (1-θ))

def success (p θ : ℝ) := p + (1-p)*θ

lemma entropy_eq {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    entropy p θ = success p θ * log (success p θ / p) +
      (1 - success p θ)*log (1-θ) := by
  have h : success p θ / p = high p θ := by unfold success high; field_simp; ring
  have h' := (div_eq_iff hp.ne').mp h
  rw [h, entropy, ← mul_assoc, mul_comm p, ← h']
  unfold success
  ring

lemma entropy_one {p : ℝ} (hp : 0 < p) : entropy p 1 = -log p := by
  rw [entropy_eq hp]
  simp [success, Real.log_inv]

lemma high_pos {m θ : ℝ} (hm : 0 < m) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < high m θ := by
  unfold high
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) (div_pos h hm)

lemma moment_zero {p : ℝ} (hp : 0 < p) (θ : ℝ) : moment p p θ 0 = 1 := by
  rw [moment, add_zero, Real.rpow_one, Real.rpow_one, high]
  field_simp
  ring

lemma power_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun ξ : ℝ => x^(1+ξ)) (x * log x) 0 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp only [zero_mul]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with ξ hξ
    change -1 < ξ at hξ
    exact Real.zero_rpow (by linarith)
  · simpa [mul_comm] using (((hasDerivAt_id' (0:ℝ)).const_add 1).const_rpow h)

lemma entropy_limit {p θ : ℝ} (hp : 0 < p) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun ξ => log (moment p p θ ξ)/ξ) (𝓝[>] 0) (𝓝 (entropy p θ)) := by
  have h : HasDerivAt (moment p p θ) (entropy p θ) 0 :=
    ((power_deriv (high_pos hp h0 h1).le).const_mul p).add
      ((power_deriv (sub_nonneg.mpr h1)).const_mul (1-p))
  have hd := h.log (by rw [moment_zero hp]; norm_num)
  rw [moment_zero hp, div_one] at hd
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  apply ht.congr'
  filter_upwards with ξ
  rw [slope_def_field, moment_zero hp, Real.log_one, sub_zero, sub_zero]

/-- At fixed mean one and fixed lower value, reducing the upper value
can only decrease a convex expectation. -/
lemma moment_mono {p m θ ξ : ℝ} (hp : 0 < p) (hm : p ≤ m) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (hξ : 0 ≤ ξ) : moment m m θ ξ ≤ moment p p θ ξ := by
  have hm' := hp.trans_le hm
  have hr := div_le_one_of_le₀ hm hm'.le
  have ht := (convexOn_rpow (show 1 ≤ 1+ξ by linarith)).2
    (show high p θ ∈ Set.Ici 0 from (high_pos hp h0 h1).le)
    (show (1-θ) ∈ Set.Ici (0:ℝ) from sub_nonneg.mpr h1)
    (div_nonneg hp.le hm'.le) (sub_nonneg.mpr hr) (by ring)
  simp only [smul_eq_mul] at ht
  have ha : p/m * high p θ + (1-p/m)*(1-θ) = high m θ := by
    unfold high
    field_simp
    ring
  rw [ha] at ht
  have hb := mul_le_mul_of_nonneg_left ht hm'.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hm'.ne',
    ← mul_assoc m, mul_sub, mul_one, mul_div_cancel₀ _ hm'.ne'] at hb
  unfold moment
  linarith only [hb]

lemma moment_error {p m θ ξ a : ℝ} (hp : 0 < p) (hm : p ≤ m) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (hξ : 0 ≤ ξ) :
    moment a m θ ξ ≤ moment p p θ ξ + |a-m| * high p θ ^ (1+ξ) := by
  have hm' := hp.trans_le hm
  have hlow := sub_nonneg.mpr h1
  have hb : 1-θ ≤ high m θ := le_add_of_nonneg_right (div_nonneg h0 hm'.le)
  have hu : high m θ ≤ high p θ :=
    add_le_add_right (div_le_div_of_nonneg_left h0 hp hm) _
  have hr : 0 ≤ 1+ξ := by linarith
  have hdiff : high m θ ^ (1+ξ) - (1-θ) ^ (1+ξ) ≤ high p θ ^ (1+ξ) :=
    (sub_le_self _ (Real.rpow_nonneg hlow _)).trans
      (Real.rpow_le_rpow (hlow.trans hb) hu hr)
  have h := mul_le_mul (le_abs_self (a-m)) hdiff
    (sub_nonneg.mpr (Real.rpow_le_rpow hlow hb hr)) (abs_nonneg _)
  apply le_trans _ (add_le_add_left (moment_mono hp hm h0 h1 hξ) _)
  unfold moment
  linarith only [h]

/-- Choose ξ small first. For that fixed ξ a single tolerance handles all
row means m ≥ p and all perturbed probabilities within that tolerance. -/
theorem uniform_cost {p θ ε : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∃ τ : ℝ, 0 < τ ∧ ∀ m a : ℝ, p ≤ m → a ≤ 1 → |a-m| ≤ τ →
      log (moment a m θ ξ) / ξ ≤ entropy p θ + ε := by
  have ht := (entropy_limit hp h0 h1).eventually
    (gt_mem_nhds (show entropy p θ < entropy p θ + ε by linarith))
  filter_upwards [ht, self_mem_nhdsWithin] with ξ hx hξ
  change 0 < ξ at hξ
  change log (moment p p θ ξ) / ξ < entropy p θ + ε at hx
  have hpos : 0 < moment p p θ ξ :=
    add_pos_of_pos_of_nonneg (mul_pos hp (Real.rpow_pos_of_pos (high_pos hp h0 h1) _))
      (mul_nonneg (sub_nonneg.mpr hp') (Real.rpow_nonneg (sub_nonneg.mpr h1) _))
  have gap := (Real.log_lt_iff_lt_exp hpos).mp ((div_lt_iff₀ hξ).mp hx)
  have hu := Real.rpow_pos_of_pos (high_pos hp h0 h1) (1+ξ)
  refine ⟨min (p/2) ((exp ((entropy p θ+ε)*ξ)-moment p p θ ξ)/high p θ ^ (1+ξ)),
    lt_min (by positivity) (div_pos (sub_pos.mpr gap) hu), ?_⟩
  intro m a hm ha he
  obtain ⟨hsmall,herr⟩ := le_min_iff.mp he
  have ha' : 0 < a := by linarith [(abs_le.mp hsmall).1]
  have hpos' : 0 < moment a m θ ξ :=
    add_pos_of_pos_of_nonneg (mul_pos ha' (Real.rpow_pos_of_pos (high_pos (hp.trans_le hm) h0 h1) _))
      (mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg (sub_nonneg.mpr h1) _))
  rw [div_le_iff₀ hξ, Real.log_le_iff_le_exp hpos']
  linarith only [moment_error (a := a) hp hm h0 h1 hξ.le, (le_div_iff₀ hu).mp herr]

/-- The two-valued calculation identifying the expectation under γ. -/
lemma indicator_moment {κ : Type*} [Fintype κ] (γ : Weights κ) (H : κ → ℝ)
    (hH : ∀ y, H y = 0 ∨ H y = 1) (m θ ξ : ℝ) :
    γ.mean (fun y => (1-θ+(θ/m)*H y)^(1+ξ)) = moment (γ.mean H) m θ ξ := by
  have e : ∀ y, (1-θ+(θ/m)*H y)^(1+ξ) =
      H y * high m θ ^ (1+ξ) + (1-H y) * (1-θ)^(1+ξ) := by
    intro y
    rcases hH y with h|h <;> simp [h,high]
  simp_rw [e]
  rw [Weights.mean_add, Weights.mean_right, Weights.mean_right, Weights.mean_sub, Weights.mean_const]
  rfl

end Overlaps.Cost
