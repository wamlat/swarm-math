import Subthree.LoebWickStep

/-! A scalar moment criterion for the centred normal, allowing variance zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v : ℝ}

structure NormalRec (ρ : Measure ℝ) (v : ℝ) : Prop where
  moments : ∀ k : ℕ, Integrable (fun x => x^k) ρ
  first : Wick.raw ρ 1 = 0
  step : ∀ k, Wick.raw ρ (k+2) = (k+1 : ℝ) * v * Wick.raw ρ k

omit [IsProbabilityMeasure ρ] in
lemma NormalRec.lp (h : NormalRec ρ v) (k : ℕ) : MemLp id k ρ := by
  by_cases hk : k = 0
  · subst k
    rw [Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact measurable_id.aestronglyMeasurable
  apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable (by exact_mod_cast hk)
    (by finiteness)).mp
  simpa only [id_eq,ENNReal.toReal_natCast,Real.rpow_natCast,norm_pow] using (h.moments k).norm

omit [IsProbabilityMeasure ρ] in
lemma NormalRec.odd (h : NormalRec ρ v) (k : ℕ) : Wick.raw ρ (2*k+1) = 0 := by
  induction k with
  | zero => exact h.first
  | succ k ih => rw [show 2*(k+1)+1 = 2*k+1+2 by omega,h.step,ih,mul_zero]

lemma wick_next (k : ℕ) : Wick.coeff (k+1) = (2*k+1) * Wick.coeff k := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k.factorial * 2^k by positivity)
  rw [Wick.coeff_succ,mul_assoc,Wick.coeff_eq,Nat.factorial_succ]

lemma NormalRec.even (h : NormalRec ρ v) (k : ℕ) :
    Wick.raw ρ (2*k) = (Wick.coeff k:ℝ)*v^k := by
  induction k with
  | zero => simp [Wick.raw,Wick.coeff_zero]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega,h.step,ih,wick_next,pow_succ]
    push_cast
    ring

end Subthree.Frob.Loeb
