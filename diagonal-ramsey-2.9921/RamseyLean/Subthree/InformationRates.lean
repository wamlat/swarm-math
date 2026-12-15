import Subthree.RapidDecay

/-! Choose the same penalty for every arity. The observation size and
length are subpolynomial, and each normalized error decays faster than
every inverse power of the logarithm. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ}

open Observe

lemma label_pos (n k : ℕ) : 0 ≤ labelCost n k := by
  unfold labelCost
  apply log_nonneg
  exact_mod_cast (show 1 ≤ k*n^2+1 by omega)

lemma label_upper (k : ℕ) : ∀ᶠ n in atTop,
    |labelCost n k| ≤ (log ((k:ℝ)+1)+2)*ell n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := by simp
  have h₁ : (((k*n^2+1 : ℕ) : ℝ)) ≤ ((k:ℝ)+1)*(n:ℝ)^2 := by
    push_cast
    nlinarith only [h]
  rw [abs_of_nonneg (label_pos _ _),labelCost]
  apply (Real.log_le_log (by positivity) h₁).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,ell]
  push_cast
  nlinarith only [Real.log_nonneg hk,Real.log_nonneg h,
    mul_nonneg (Real.log_nonneg hk) (Real.log_nonneg h)]

lemma slow_label (k : ℕ) : Slow (fun n => labelCost n k) := by
  apply ((Slow.constant (log ((k:ℝ)+1)+2)).mul slow_ell).smaller
  filter_upwards [label_upper k] with n hn
  exact ⟨label_pos n k,(le_abs_self _).trans hn⟩

theorem size_limit (k : ℕ) (hf : Slow f) :
    Slow (fun n => f n + labelCost n k / penalty n) :=
  hf.add (slow_label k).inv_penalty

theorem length_limit (k : ℕ) (C : ℝ) (hf : Slow f) :
    Slow (fun n => lengthBound n k C (penalty n) (f n)) := by
  unfold lengthBound
  simpa only [div_eq_mul_inv] using
    ((Slow.constant (log (1+4*(k:ℝ)))).add (size_limit k hf)).mul
      (Slow.constant (Labels.speed (k*C))⁻¹)

lemma radius_limit (k d : ℕ) :
    Rapid (fun n => radius (penalty n) (labelCost n k) d) := by
  have ht := ((rapid_penalty.mul_log_bound (label_upper k)).const (d:ℝ)).const 4
  apply ht.sqrt.congr
  exact Eventually.of_forall fun n => by
    dsimp only [radius]
    apply congrArg Real.sqrt
    ring

theorem normalized_error (k d : ℕ) :
    Rapid (fun n : ℕ => errorBound n k (penalty n) d / (n:ℝ)^d) := by
  apply (((radius_limit k d).const (d:ℝ)).right ((k:ℝ)^d)).congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [errorBound,capacity,Nat.cast_mul,mul_pow]
  field_simp

theorem residual_limit (k : ℕ) (C : ℝ) (hf : Slow f) :
    Rapid (fun n : ℕ => Residual.bound n k C (penalty n) (f n) / (n:ℝ)^2) := by
  have hc : Slow (fun n => Labels.shortCost n C C) := by
    simpa only [Labels.shortCost,div_eq_mul_inv] using
      (((Slow.constant C).mul slow_log).add (Slow.constant 5)).mul
        (Slow.constant (Labels.speed C)⁻¹)
  have ha := (normalized_error k 2).mul_ell.const
    (1+max (Labels.unitCost C C) (Labels.unitCost C C))
  have hb := (((Slow.constant 2).mul hc).mul (length_limit k C hf)).div_nat
  apply (ha.add hb).congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold Residual.bound Labels.cutoff ell
  field_simp

end Rates
end Subthree
