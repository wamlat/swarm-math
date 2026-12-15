import Subthree.TestSquare

/-! Bound the entropy of the test weight using its fourth moment. -/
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
variable {δ B M : ℝ}

lemma mean_entropy (hg : D.Tails n τ F ν v H γ C) (he : 0 ≤ ε) (hb : 4*ε ≤ γ) :
    μ.mean (fun i => ν.mean fun j => Ent.xlog (D.test n τ ε F v H ν i j)) ≤
      1+(1+(C+exp 1)) := by
  have hu := D.test_cap n τ ε F v H ν
  have he' := μ.mean_mono fun i => ν.mean_mono fun j => entropy_entry _ (hu.nonneg i j)
  simp only [Weights.mean_add,Weights.mean_const] at he'
  exact he'.trans (add_le_add le_rfl (D.test_fourth hg he hb))

lemma mean_error (hg : D.Tails n τ F ν v H γ C) (he : 0 ≤ ε) (hb : 4*ε ≤ γ)
    (hc : ε*(9*(C+exp 1)+C) ≤ γ^2)
    (hl : D.smallTerms n τ F v ν ≤ 1) :
    μ.mean (fun i => ν.mean fun j => |D.test n τ ε F v H ν i j - 1 - ε*(2*τ*H i j)|) ≤
      2*ε := by
  apply (D.test_error hg he (by linarith only [he,hb])).trans
  rw [two_mul]
  apply add_le_add (mul_le_of_le_one_right he hl)
  have hh := hg.rate
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),sq ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc he


end Band

end Residual

end Subthree.Frob
