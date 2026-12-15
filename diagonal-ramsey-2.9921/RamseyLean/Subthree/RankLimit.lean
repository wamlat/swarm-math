import Subthree.TopPass

/-! Every threshold tending to zero suffices for the projection estimate in the two-slot split. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Band
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

theorem Compact.top_pass (h : Compact μ x n) {δ : ℕ → ℝ} (hd : Tendsto δ U (𝓝 0))
    {B ρ : ℝ} (hb : 0 < B) (hp : 0 < ρ) :
    ∀ᶠ i in U, ∀ {J : Type} [Fintype J] (A : Matrix J (I i × I i) ℝ),
      Op A 1 → ‖A‖^2 ≤ B*(n i:ℝ)^2 →
      ‖A * (low (μ i) (x i) (δ i) * secondMoment (μ i) (x i) *
        (low (μ i) (x i) (δ i))ᵀ)‖ ≤ ρ := by
  obtain ⟨d,hd',hu⟩ := h B hb (ρ^2) (by positivity)
  filter_upwards [hu,hd.eventually (ge_mem_nhds hd')] with i hi hk J _ A ha hA
  rw [low_covariance]
  exact le_of_sq_le_sq ((hi.mono le_rfl hk le_rfl) A ha hA) hp.le

theorem Compact.projected_limit (h : Compact μ x n) {δ : ℕ → ℝ} (hd : Tendsto δ U (𝓝 0))
    {B : ℝ} (hb : 0 < B) {A : ∀ i, Matrix (J i) (I i × I i) ℝ}
    (ha : ∀ᶠ i in U, Op (A i) 1 ∧ ‖A i‖^2 ≤ B*(n i:ℝ)^2) :
    Tendsto (fun i => ‖A i * tailMatrix (μ i) (x i) (δ i)‖) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ha,h.top_pass hd hb (half_pos he)] with i hi hk
  have hu := hk (A i) hi.1 hi.2
  rw [low_covariance] at hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact hu.trans_lt (half_lt_self he)

end Band

end Residual

end Subthree.Frob
