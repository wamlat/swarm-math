import Subthree.Stationary

/-! The first variation in column weights. Compare the affine minorant
of the row norm with the exact ℓʰ norm, where r h = τ. The older
calculation for a square root of the norm does not apply here. -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Filter Topology Finset
open Overlaps.Cert (Arm factor)
variable {V : Type} [Fintype V] {p r ξ D : ℝ} {n : ℕ}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ}

def response (A : Arm V p r) (f : V → ℝ) (i : V) :=
  (∑ y, A.ν.mass y * A.H i y * f y) / A.Δ i

def rows (A : Arm V p r) (c : V → ℝ) (n : ℕ) (ν : Weights V) :=
  ∑ i, c i * factor p A.H n ν A.β i

def normPath (ζ : Weights V) (q : ℝ) (f : V → ℝ) (t : ℝ) :=
  (ζ.mean (fun y => (1 + t*f y)^q)) ^ (1/q)

lemma derivative (ζ : Weights V) {q : ℝ} (hq : 0 < q) (f : V → ℝ) :
    HasDerivAt (normPath ζ q f) (ζ.mean f) 0 := by
  have h : ∀ y, HasDerivAt (fun t : ℝ => (1 + t*f y)^q) (q*f y) 0 := by
    intro y
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (f y)).const_add 1).rpow_const
      (p := q) (Or.inl (by simp))
    simpa [mul_comm] using h
  have hm := ζ.deriv_mean (f := fun y (t:ℝ) => (1+t*f y)^q) h
  have hd := hm.rpow_const (p := 1/q) (Or.inl (by simp [Weights.mean_const]))
  simp only [zero_mul, add_zero, one_rpow, Weights.mean_const, mul_one, Weights.mean_scale] at hd
  convert hd using 1
  · rfl
  field_simp

variable (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
include st hn hD

lemma rows_minor {f : V → ℝ} {t : ℝ} (ht : ∀ y, 0 ≤ 1+t*f y)
    (hm : A.ν.mean (fun y => 1+t*f y) = 1) :
    (μ.mean (fun i => (max (1+t*response A f i) 0)^n))^(1/(n:ℝ)) ≤
      (rows A c n (A.ν.change (fun y => 1+t*f y) ht hm)/D)^(1/(n:ℝ)) := by
  let ν' := A.ν.change (fun y => 1+t*f y) ht hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  apply Real.rpow_le_rpow (μ.mean_nonneg (fun i => pow_nonneg (le_max_right _ _) _)) _
    (one_div_pos.mpr hp).le
  rw [le_div_iff₀ hD, Weights.mean, sum_mul, rows]
  apply sum_le_sum
  intro i _
  rw [mul_right_comm (μ.mass i),st.mass, mul_assoc,factor,← mul_pow,mul_assoc]
  rcases le_or_gt (A.Δ i) 0 with hi|hi
  · rw [max_eq_right (show A.ν.excess A.H p A.β i ≤ 0 from hi),zero_mul,mul_zero,
        zero_pow (Nat.zero_lt_of_lt hn).ne',mul_zero]
    exact mul_nonneg (st.nonneg i) (pow_nonneg (mul_nonneg A.bp.le (le_max_right _ _)) n)
  have hid : A.Δ i * (1+t*response A f i) = ν'.excess A.H p A.β i := by
    unfold response ν' Weights.excess
    rw [A.ν.direction_mean f _ t ht hm]
    field_simp
    unfold Arm.Δ Weights.excess
    ring
  unfold factor
  change c i * (A.β * (max (A.Δ i) 0 * _)) ^ n ≤ _
  rw [max_eq_left hi.le,mul_max_of_nonneg _ _ hi.le,mul_zero,hid]

lemma minorant {f : V → ℝ} {t : ℝ} (ht : ∀ y, 0 ≤ 1+t*f y)
    (hm : A.ν.mean (fun y => 1+t*f y) = 1) :
    1+t*μ.mean (response A f) ≤
      (rows A c n (A.ν.change (fun y => 1+t*f y) ht hm)/D)^(1/(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have he : (n:ℝ)*(1/n) = 1 := mul_one_div_cancel hp.ne'
  have h := μ.tangent_rows (one_div_pos.mpr hp).le he.ge (fun i => t*response A f i)
  rw [he,one_mul,Weights.mean_scale] at h
  exact h.trans (rows_minor st hn hD ht hm)

variable (hx : 0 < ξ) (he : r*(1+ξ) = n)
include hx he

lemma rows_upper {f : V → ℝ} {t : ℝ} (ht : ∀ y, 0 ≤ 1+t*f y)
    (hm : A.ν.mean (fun y => 1+t*f y) = 1) :
    (rows A c n (A.ν.change (fun y => 1+t*f y) ht hm)/D)^(1/(n:ℝ)) ≤ normPath (A.ν.escort (1+ξ)) (1+ξ) f t := by
  let ν' := A.ν.change (fun y => 1+t*f y) ht hm
  have hr := st.move ν' (by intro y hy; simp [ν',Weights.change,hy]) A.β ⟨A.bp.le,A.bl.le⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hr' : rows A c n ν'/D ≤ exp (ν'.penaltyLog r ξ - A.ν.penaltyLog r ξ) :=
    (div_le_iff₀ hD).mpr (hr.trans_eq (mul_comm _ _))
  have hx' : 0 ≤ rows A c n ν'/D :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (st.nonneg i)
      (pow_nonneg (mul_nonneg A.bp.le (le_max_right _ _)) n)) hD.le
  apply (Real.rpow_le_rpow hx' hr' (one_div_pos.mpr hp).le).trans_eq
  have hpow := A.ν.escort_ratio (1+ξ) _ ht hm
  unfold normPath
  rw [← hpow]
  change _ = (ν'.powerSum (1+ξ) / A.ν.powerSum (1+ξ)) ^ (1/(1+ξ))
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,
    Real.rpow_def_of_pos (div_pos (ν'.powerSum_pos _) (A.ν.powerSum_pos _)),
    log_div (ν'.powerSum_pos _).ne' (A.ν.powerSum_pos _).ne']
  unfold Weights.penaltyLog
  congr 1
  field_simp
  rw [← he]
  ring

lemma norm_bound {f : V → ℝ} {t : ℝ} (ht : ∀ y, 0 ≤ 1+t*f y)
    (hm : A.ν.mean (fun y => 1+t*f y) = 1) :
    1+t*μ.mean (response A f) ≤ normPath (A.ν.escort (1+ξ)) (1+ξ) f t := by
  exact (minorant st hn hD ht hm).trans (rows_upper st hn hD hx he ht hm)

theorem balance (f : V → ℝ) (hf : A.ν.mean f = 0) :
    μ.mean (response A f) = (A.ν.escort (1+ξ)).mean f := by
  let ζ := A.ν.escort (1+ξ)
  let a := μ.mean (response A f)
  have hloc : IsLocalMin (fun t => normPath ζ (1+ξ) f t - (1+t*a)) 0 := by
    have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, 0 ≤ 1+t*f y := by
      apply eventually_all.mpr
      intro y
      exact (show ContinuousAt (fun t : ℝ => 1 + t*f y) 0 by fun_prop).eventually
        (le_mem_nhds (by simp : (0:ℝ) < 1 + 0*f y))
    change ∀ᶠ t in 𝓝 (0:ℝ), normPath ζ (1+ξ) f 0 - (1+0*a) ≤ normPath ζ (1+ξ) f t - (1+t*a)
    filter_upwards [hp] with t ht
    have hz : normPath ζ (1+ξ) f 0 = 1 := by simp [normPath,Weights.mean_const]
    rw [hz,zero_mul,add_zero,sub_self]
    exact sub_nonneg.mpr (norm_bound st hn hD hx he ht
      (by rw [Weights.mean_add,Weights.mean_scale,Weights.mean_const,hf,mul_zero,add_zero]))
  have hd := hloc.hasDerivAt_eq_zero ((derivative ζ (show 0 < 1+ξ by positivity) f).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1))
  change a = ζ.mean f
  linarith only [hd]

end Subthree.Variation
