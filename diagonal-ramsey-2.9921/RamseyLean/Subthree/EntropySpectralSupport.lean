import Subthree.EntropyForm

/-! A uniform bound on the slope gives a bounded supporting family. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

lemma spec_bound (ha : 0 < a) (hk : 0 < k) (hc : dphi a (C^2) ≤ k)
    (hz : ∀ v, ‖z v‖ ≤ C) (ρ : Weights V) (v : V) : |specSlope a k z ρ v| ≤ C^2 := by
  have hop : Op (specMat a z ρ) k := (moments ρ z).q.operator hk.le fun i =>
    (dphi_bound ha ((moments ρ z).nn i) ((moments ρ z).upper hz i)).trans hc
  have : 0 ≤ C := (norm_nonneg _).trans (hz v)
  rw [specSlope,abs_mul,abs_of_pos (inv_pos.mpr hk),inv_mul_le_iff₀ hk,
    pow_two, mul_left_comm]
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul (hz v) ((hop _).trans (mul_le_mul_of_nonneg_left (hz v) hk.le))
    (norm_nonneg _) this

theorem spec_support (ha : 0 < a) (hk : 0 < k) (hc : dphi a (C^2) ≤ k)
    (hz : ∀ v, ‖z v‖ ≤ C) : Supports (specPot a k z) (specSlope a k z) (C^2) := by
  refine ⟨spec_bound ha hk hc hz,fun ρ σ => sub_nonneg.mp ?_⟩
  exact (mul_nonneg (inv_nonneg.mpr hk.le) (sq_nonneg _)).trans (spec_gap ha hk z ρ σ)


end Ent

end Subthree
