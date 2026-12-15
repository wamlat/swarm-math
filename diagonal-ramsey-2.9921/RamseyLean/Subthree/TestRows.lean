import Subthree.Fraction

/-! The fractional-power test at an actual score maximum. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset Tails
open Overlaps.Cert (Arm factor)
variable {V : Type} [Fintype V] {p r ξ D u δ a : ℝ} {n : ℕ} {ρ : Weights V}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ} {S : Finset V}

def X (A : Arm V p r) (ρ : Weights V) (S : Finset V) (a : ℝ) (i : V) :=
  z ρ S a * max ((test ρ S a).excess A.H p A.β i) 0 / A.Δ i

lemma cancel (h : A.ν.carried S) (hx : 0 < ξ) (he : r*(1+ξ) = n) (ha : a*(1+ξ) = ξ) :
    (z ρ S a)^n * exp ((test ρ S a).penaltyLog r ξ - A.ν.penaltyLog r ξ) ≤ 1 := by
  have hz := zp ρ S a
  have ht := test_power (ρ := ρ) (Weights.carried_card h) hx ha
  rw [← log_le_log_iff (by positivity) one_pos,log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_pow,log_one,Weights.penaltyLog,ht,
    log_div (exp_pos _).ne' (Real.rpow_pos_of_pos hz _).ne', log_exp,log_rpow hz]
  linarith only [Weights.penalty_support h hx A.rn,congrArg (fun t => t*log (z ρ S a)) he]

lemma power (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
    (hx : 0 < ξ) (he : r*(1+ξ) = n) (h : A.ν.carried S) (ha : a*(1+ξ) = ξ)
    (hr : AC ρ A.ν) :
    μ.mean (fun i => (X A ρ S a i)^n) ≤ 1 := by
  let ν' := test ρ S a
  have hh := st.move ν' (by
    intro i hi
    have hz := le_antisymm (not_lt.mp fun hu => (hr i hu).ne' hi) (ρ.nonneg i)
    simp [ν',test,q,hz]) A.β ⟨A.bp.le,A.bl.le⟩
  have hz := zp ρ S a
  apply le_of_mul_le_mul_right _ hD
  rw [Weights.mean,sum_mul,one_mul]
  calc
    _ ≤ (z ρ S a)^n * ∑ i, c i * factor p A.H n ν' A.β i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rcases (μ.nonneg i).eq_or_lt with hi|hi
      · rw [← hi,zero_mul,zero_mul]
        exact mul_nonneg (pow_nonneg hz.le _) (mul_nonneg (st.nonneg i)
          (pow_nonneg (mul_nonneg A.bp.le (le_max_right _ _)) _))
      have hd := st.active hD hn i hi
      rw [mul_right_comm (μ.mass i),st.mass,factor,factor,
        max_eq_left (show 0 ≤ A.ν.excess A.H p A.β i from hd.le)]
      apply le_of_eq
      change c i * (A.β * A.Δ i)^n * (X A ρ S a i)^n = _
      unfold X ν'
      rw [mul_assoc,← mul_pow, show A.β * A.Δ i * (z ρ S a *
        max ((test ρ S a).excess A.H p A.β i) 0 / A.Δ i) =
        z ρ S a * (A.β * max ((test ρ S a).excess A.H p A.β i) 0) by field_simp]
      rw [mul_pow]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hz.le _)).trans
      rw [mul_left_comm]
      exact mul_le_of_le_one_right hD.le (cancel h hx he ha)

variable [DecidableEq V]

lemma approximation (h : ρ.carried S) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {i : V} (hi : 0 < A.Δ i) (n : ℕ) :
    A.Δ i * ρ.mean (Matrix.L A n i) ≤
      A.Δ i * (n * (X A ρ S a i-1)) + n*a*(ρ.mean (Tails.J ρ S)+1) := by
  have h0 := error h ha ha' (A.indicator i)
  have h1 := mul_le_of_le_one_left (add_nonneg A.hp.le A.bp.le) (small h ha ha')
  have h2 := mul_le_mul_of_nonneg_left
    (le_max_left ((test ρ S a).excess A.H p A.β i) 0) (zp ρ S a).le
  unfold Weights.excess at h2
  have h3 : ρ.mean (A.H i) - A.ν.mean (A.H i) ≤
      A.Δ i*(X A ρ S a i - 1) + a*(ρ.mean (Tails.J ρ S)+1) := by
    rw [mul_sub (A.Δ i),X,mul_div_cancel₀ _ hi.ne']
    unfold Arm.Δ Weights.excess
    linarith only [h0,h1,h2]
  unfold Matrix.L
  simp only [Weights.mean_scale,Weights.mean_sub,Weights.mean_const,
    ← mul_assoc, mul_div_cancel₀ _ hi.ne']
  linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)]

lemma rangeX (h : ρ.carried S) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {i : V} (hi : 0 < A.Δ i) :
    0 ≤ X A ρ S a i ∧ A.Δ i * X A ρ S a i ≤ 1 := by
  have hz := zp ρ S a
  unfold X
  rw [mul_div_cancel₀ _ hi.ne']
  refine ⟨div_nonneg (mul_nonneg hz.le (le_max_right _ _)) hi.le,
    (mul_le_of_le_one_right hz.le (max_le ?_ zero_le_one)).trans (small h ha ha')⟩
  unfold Weights.excess
  linarith [A.mean_le (test ρ S a) i,A.hp,A.bp]

end Subthree.Ent

