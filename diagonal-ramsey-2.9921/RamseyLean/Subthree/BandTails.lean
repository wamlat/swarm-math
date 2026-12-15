import Subthree.ExponentialPair

/-! Positive exponential moments at a common rate for the band exponent and its replacement. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}

structure Tails (n τ : ℝ) (F : Matrix I I ℝ) (ν : Weights V)
    (v : V → Vec I) (H : W → V → ℝ) (γ C : ℝ) : Prop where
  rate : 0 < γ
  full : μ.mean (fun i => ν.mean fun j => exp (γ*D.exponentTest n τ F v H i j)) ≤ C+exp 1
  linear : μ.mean (fun i => ν.mean fun j => exp (γ*|2*τ*H i j|)) ≤ C

theorem tails (h : D.Cut n t F) (hp : Projected μ x n q)
    (ht : K₁ ≤ t) (hτ : 1 ≤ τ) (hv : ∀ y, ‖v y‖^2 ≤ K₁*n)
    (hg : 0 < γ) (hr : 2*γ ≤ q/τ^4)
    (hl : ∀ i, ν.mean (fun j => exp (2*γ*|2*τ*H i j|)) ≤ C) :
    D.Tails n τ F ν v H γ C := by
  have hQ (j : V) : (D.Q n F (v j)).trace ≤ τ^2*n := by
    apply (D.Q_trace h _).trans
    rw [inv_mul_le_iff₀ h.level,← mul_assoc]
    apply (hv j).trans
    exact mul_le_mul_of_nonneg_right
      (ht.trans (le_mul_of_one_le_right h.level.le (one_le_pow₀ hτ))) h.power.le
  refine ⟨hg,?_,?_⟩
  · apply exponential_pair hg.le hl
      (fun j => hp.damped (D.Q_pos _ _ _) (hQ j) (zero_lt_one.trans_le hτ) (by positivity) hr)
    intro i j
    rw [exponentTest,p,p₂,add_sub_assoc]
  apply μ.mean_le
  intro i
  apply le_trans _ (hl i)
  apply ν.mean_mono
  intro j
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith only [hg]) (abs_nonneg _)


end Band

end Residual

end Subthree.Frob
