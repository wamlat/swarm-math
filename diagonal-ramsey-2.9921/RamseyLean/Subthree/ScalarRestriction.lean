import Subthree.SignExponential

/-! Split a scalar input into a bounded function and an error controlled by its fourth moment. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

open Weighted
variable {f : V → ℝ} {k : W → ℝ} {D : V → I → ℝ}

def trim (t x : ℝ) := if |x| ≤ t then x/t else 0

lemma trim_unit (ht : 0 < t) (x : ℝ) : |trim t x| ≤ 1 := by
  unfold trim
  split
  · rename_i h
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact h
  simp

lemma trim_loss (ht : 0 < t) (x : ℝ) :
    (x - t * trim t x)^2 ≤ (t^2)⁻¹ * x^4 := by
  unfold trim
  split
  · rw [mul_div_cancel₀ _ ht.ne',sub_self]
    simp
    positivity
  rename_i h
  rw [mul_zero,sub_zero,le_inv_mul_iff₀ (by positivity),
    show x^4 = x^2*x^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ ht.le (le_of_not_ge h) 2).trans_eq (sq_abs _)

def Fourth (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (C : ℝ) :=
  ∀ g : V → ℝ, (∀ y, |g y| ≤ 1) → μ.mean (fun i => action ν L g i ^ 4) ≤ C

lemma Fourth.restrict (h : Fourth μ ν L C) (hf : ∀ y, |f y| ≤ 1)
    (hk : ∀ i, k i = 0 ∨ k i = 1) :
    μ.mean (fun i => k i * action ν L f i ^ 2) ≤ √(μ.mean k * C) := by
  apply Real.le_sqrt_of_sq_le
  apply (Variation.cs μ k (fun i => action ν L f i ^ 2)).trans
  have he (i) : k i ^ 2 = k i := by rcases hk i with h|h <;> simp [h]
  simp only [he,← pow_mul]
  exact mul_le_mul_of_nonneg_left (h f hf) (μ.mean_nonneg fun i => by
    rcases hk i with hi|hi <;> simp [hi])

end Subthree.Signs
