import Subthree.SamplingExponential

/-! A finite two-sided exponential tail bound for the sum of the centered draws. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

open scoped Classical

def hit (p : Prop) : ℝ := if p then 1 else 0

lemma hit_mem (p : Prop) : hit p ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

lemma hit_one {p : Prop} (h : p) : hit p = 1 := by simp [hit,h]

lemma hit_zero {p : Prop} (h : ¬p) : hit p = 0 := by simp [hit,h]

lemma exponential_majorant (ht : 0 ≤ t) (z h : ℝ) :
    hit (h < |z|) ≤ exp (-(t*h))*(exp (t*z)+exp (-t*z)) := by
  by_cases he : h < |z|
  · rw [hit_one he,mul_add,← Real.exp_add,← Real.exp_add]
    have hu : 1 ≤ exp (-(t*h)+t*|z|) :=
      Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left he.le ht])
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz] at hu
      exact hu.trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [abs_of_nonpos hz,mul_neg,← neg_mul t z] at hu
    exact hu.trans (le_add_of_nonneg_left (exp_pos _).le)
  rw [hit_zero he]
  positivity

lemma tail_bound (ht : 0 ≤ t) (h₁ : μ.mean (fun v => exp (t*f v)) ≤ exp a)
    (h₂ : μ.mean (fun v => exp (-t*f v)) ≤ exp a) (h : ℝ) :
    μ.mean (fun v => hit (h < |f v|)) ≤ 2*exp (a - t*h) := by
  apply (μ.mean_mono fun v => exponential_majorant ht (f v) h).trans
  rw [Weights.mean_scale,Weights.mean_add]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le).trans_eq
  rw [sub_eq_add_neg,Real.exp_add]
  ring


end Sampling

end Subthree
