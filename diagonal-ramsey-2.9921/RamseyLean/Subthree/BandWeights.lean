import Subthree.BandTaylor

/-! A uniform fourth moment for the normalized weight also bounds its entropy. -/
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

lemma test_fourth (h : D.Tails n τ F ν v H γ C) (he : 0 ≤ ε) (hb : 4*ε ≤ γ) :
    μ.mean (fun i => ν.mean fun j => D.test n τ ε F v H ν i j ^ 4) ≤ 1+(C+exp 1) := by
  let Z := D.exponentTest n τ F v H
  have hi (i : W) (j : V) : D.test n τ ε F v H ν i j ^ 4 ≤ 1 + exp (γ*Z i j) := by
    apply (pow_le_pow_left₀ ((D.test_cap n τ ε F v H ν).nonneg i j)
      (trimmed_le μ ν (w := fun i j => exp (ε * Z i j)) (fun _ _ => (exp_pos _).le) i j) 4).trans
    rw [← Real.exp_nat_mul]
    push_cast
    rcases le_total 0 (Z i j) with hz|hz
    · apply le_add_of_nonneg_of_le zero_le_one
      rw [Real.exp_le_exp,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb hz
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [Real.exp_le_one_iff,← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
  apply (μ.mean_mono fun i => ν.mean_mono (hi i)).trans
  simp only [Weights.mean_add,Weights.mean_const]
  exact add_le_add le_rfl h.full

lemma entropy_entry (x : ℝ) (hx : 0 ≤ x) : Ent.xlog x ≤ 1+x^4 := by
  rcases hx.eq_or_lt with hz|hp
  · simp [← hz,Ent.xlog_zero]
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hx
  unfold Ent.xlog
  nlinarith only [he,hx,sq_nonneg (x^2-1),sq_nonneg (x^2)]


end Band

end Residual

end Subthree.Frob
