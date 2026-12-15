import Subthree.Coefficients

/-! Positive Taylor coefficients give multiplicative convexity. We
compare the two ordered sums directly, with no division at the origin. -/
noncomputable section
namespace Subthree.Poisson
open Real Finset

lemma phi_series (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+2)/((n+2).factorial:ℝ)) (φ x) := by
  have e : HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  convert (hasSum_nat_add_iff' 2).mpr e using 1
  simp [sum_range_succ,φ]
  ring

lemma covariance {w f g : ℕ → ℝ} {s x y z : ℝ}
    (hn : ∀ n, 0 ≤ w n) (hf : Antitone f) (hg : Antitone g)
    (hs : HasSum w s) (hx : HasSum (fun n => f n*w n) x)
    (hy : HasSum (fun n => g n*w n) y)
    (hz : HasSum (fun n => f n*g n*w n) z) : x*y ≤ z*s := by
  have ho := ((hz.mul_right s).sub (hx.mul_right y)).add
    ((hs.mul_right z).sub (hy.mul_right x))
  have ht : 0 ≤ z*s-x*y+(s*z-y*x) := by
    apply HasSum.nonneg _ ho
    intro i
    apply HasSum.nonneg _ (((hs.mul_left (f i*g i*w i)).sub
      (hy.mul_left (f i*w i))).add ((hz.mul_left (w i)).sub (hx.mul_left (g i*w i))))
    intro j
    have he : 0 ≤ (f i-f j)*(g i-g j) := by
      rcases le_total i j with h|h
      · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    linarith only [mul_nonneg he (mul_nonneg (hn i) (hn j))]
  linarith only [ht]

lemma phi_mul {u v H : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hH : 0 ≤ H) :
    φ (u*H)*φ (v*H) ≤ φ (u*(v*H))*φ H := by
  let w := fun n : ℕ => H^(n+2)/((n+2).factorial:ℝ)
  let f := fun (u : ℝ) (n : ℕ) => u^(n+2)
  have ha {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : Antitone (f a) :=
    fun _ _ e => pow_le_pow_of_le_one h.1 h.2 (Nat.add_le_add_right e 2)
  have he (a : ℝ) : HasSum (fun n => f a n*w n) (φ (a*H)) := by
    simpa only [f,w,mul_pow,mul_div_assoc] using phi_series (a*H)
  apply covariance (w := w) (fun _ => by unfold w; positivity)
    (ha hu) (ha hv) (phi_series H) (he u) (he v)
  simpa only [f,w,mul_pow,mul_assoc] using he (u*v)

lemma φ_pos {x : ℝ} (hx : 0 < x) : 0 < φ x := by
  unfold φ
  linarith only [add_one_lt_exp hx.ne']

lemma endpoint {t H z p : ℝ} (c : Coeff t) (hH : 0 < H) (hz : 0 ≤ z) (ht : z ≤ H)
    (hp : c.β*(φ (H/c.β) - φ (c.v.val*H)) ≤ (1+p)*φ H) :
    c.β*(φ (z/c.β) - φ (c.v.val*z)) ≤ (1+p)*φ z := by
  have hu : z/H ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hz hH.le,(div_le_one hH).mpr ht⟩
  have h₁ := phi_mul hu (rational_range c.v) hH.le
  have h₂ := phi_mul hu ⟨c.pos.le,c.top⟩ (div_nonneg hH.le c.pos.le)
  have h₃ : z/H*(c.v.val*H) = c.v.val*z := by field_simp
  have h₄ : z/H*(H/c.β) = z/c.β := by field_simp
  rw [div_mul_cancel₀ _ hH.ne',h₃] at h₁
  rw [h₄,mul_div_cancel₀ _ c.pos.ne',div_mul_cancel₀ _ hH.ne'] at h₂
  apply le_of_mul_le_mul_right _ (φ_pos hH)
  linarith only [mul_le_mul_of_nonneg_right hp (φ_nn z),
    mul_le_mul_of_nonneg_left h₁ c.pos.le, mul_le_mul_of_nonneg_left h₂ c.pos.le]

end Subthree.Poisson
