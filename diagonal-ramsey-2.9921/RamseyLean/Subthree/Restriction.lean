import Subthree.Variation

/-! Concentration estimate for the escort measure, including the exact
cardinality factor that comes from the support loss. -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Finset
open Overlaps.Cert (Arm)
variable {V : Type} [Fintype V] {p r ξ D : ℝ} {n : ℕ}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ}

theorem tangent (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
    (hx : 0 < ξ) (he : r*(1+ξ) = n) (T : V → ℝ) (ht : ∀ y, 0 ≤ T y)
    (hm : A.ν.mean T = 1) {z : ℝ}
    (h : rows A c n (A.ν.change T ht hm) ≤ D * exp
      ((A.ν.change T ht hm).penaltyLog r ξ - A.ν.penaltyLog r ξ + z)) :
    (A.ν.escort (1+ξ)).mean T ≤
      exp ((r * log ((A.ν.escort (1+ξ)).mean (fun y => T y ^ (1+ξ))) + z)/n) := by
  let f := fun y => T y - 1
  have hf : A.ν.mean f = 0 := by unfold f; rw [Weights.mean_sub,Weights.mean_const,hm,sub_self]
  have hid : (fun y => 1+(1:ℝ)*f y) = T := by funext i;unfold f;ring
  have hmin := minorant st hn hD (f := f) (t := 1)
    (by intro y; rw [show 1+(1:ℝ)*f y = T y from congrFun hid y]; exact ht y : ∀ y, 0 ≤ 1+(1:ℝ)*f y)
    (by rw [hid]; exact hm)
  rw [balance st hn hD hx he f hf,one_mul] at hmin
  have hb : 1 + (A.ν.escort (1+ξ)).mean f = (A.ν.escort (1+ξ)).mean T := by
    unfold f; rw [Weights.mean_sub,Weights.mean_const];ring
  rw [hb] at hmin
  have hν : ∀ (ht' : ∀ y, 0 ≤ 1 + (1:ℝ)*f y)
      (hm' : A.ν.mean (fun y => 1+(1:ℝ)*f y) = 1),
      A.ν.change _ ht' hm' = A.ν.change T ht hm := by
    intro ht' hm'
    simp only [hid]
  rw [hν] at hmin
  let ν' := A.ν.change T ht hm
  have hh : rows A c n ν'/D ≤ exp (ν'.penaltyLog r ξ - A.ν.penaltyLog r ξ + z) :=
    (div_le_iff₀ hD).mpr (h.trans_eq (mul_comm _ _))
  have hn' : 0 ≤ rows A c n ν'/D :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (st.nonneg i)
      (pow_nonneg (mul_nonneg A.bp.le (le_max_right _ _)) n)) hD.le
  apply hmin.trans
  apply (Real.rpow_le_rpow hn' hh (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,← A.ν.escort_ratio _ T ht hm,
    Real.log_div (ν'.powerSum_pos _).ne' (A.ν.powerSum_pos _).ne']
  unfold Weights.penaltyLog ν'
  congr 1
  ring

variable [DecidableEq V]
def massOn (ν : Weights V) (E : Finset V) := ν.mean (fun y => if y ∈ E then 1 else 0)

lemma restriction (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
    (hx : 0 < ξ) (he : r*(1+ξ) = n) (E : Finset V)
    (hζ : 0 < massOn (A.ν.escort (1+ξ)) E) {z : ℝ}
    (h : ∀ ν' : Weights V, ν'.carried E → (∀ y, A.ν.mass y = 0 → ν'.mass y = 0) →
      rows A c n ν' ≤ D * exp (ν'.penaltyLog r ξ - A.ν.penaltyLog r ξ + z)) :
    r*ξ*log (massOn (A.ν.escort (1+ξ)) E) ≤ z := by
  let a := massOn A.ν E
  let b := massOn (A.ν.escort (1+ξ)) E
  let g : V → ℝ := fun y => if y ∈ E then 1 else 0
  have hg (y) : 0 ≤ g y := by simp [g];split <;> norm_num
  have ha : 0 < a := by
    rcases (A.ν.mean_nonneg hg).eq_or_lt with h0|h0
    · exact False.elim (hζ.ne' (A.ν.mean_of_support (A.ν.escort (1+ξ)) hg
        (by intro y hy; simp [Weights.escort,hy,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]) h0.symm))
    · exact h0
  let T := fun y => a⁻¹*g y
  have ht : ∀ y, 0 ≤ T y := fun y => mul_nonneg (by positivity) (hg y)
  have hm : A.ν.mean T = 1 := by
    unfold T
    rw [Weights.mean_scale]
    exact inv_mul_cancel₀ ha.ne'
  have hT : (A.ν.change T ht hm).carried E := by
    intro i hi
    simp [Weights.change,T,g,hi]
  have H := tangent st hn hD hx he T ht hm (h _ hT (by
    intro i hi; simp [Weights.change,hi]))
  have hv : (fun y => T y ^ (1+ξ)) = fun y => (a⁻¹)^(1+ξ)*g y := by
    funext y
    by_cases hy : y ∈ E <;> simp [T,g,hy,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]
  rw [hv,Weights.mean_scale] at H
  rw [Weights.mean_scale] at H
  change a⁻¹*b ≤ exp ((r*log ((a⁻¹)^(1+ξ)*b)+z)/n) at H
  have hb : 0 < b := hζ
  rw [← Real.log_le_iff_le_exp (by positivity),
    log_mul (by positivity) hb.ne',log_mul (by positivity) hb.ne',
    Real.log_rpow (by positivity), le_div_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hn : 0 < (n:ℝ)),
    ← he] at H
  change r*ξ*log b ≤ z
  linarith only [H]

end Subthree.Variation
