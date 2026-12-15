import Subthree.BulkCutTop

/-! Covariance at scale 1 / √n gives a constant total energy after rescaling by n. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

open Residual.Retain Residual.Localize
variable {A : Matrix W I ℝ} {B : Matrix I V ℝ} {P : Matrix I I ℝ}

lemma energy_top (ht : Top B n (b/√n)) (hn : 1 ≤ n) (hk : 0 < K)
    (ha : ‖A‖^2 ≤ K) (ho : Op A (√(K/√n))) :
    n*‖A*B‖^2 ≤ K*b := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hp : 0 < K/√n := by positivity
  have hs := Real.sq_sqrt hn'.le
  have hl : ‖A‖^2 ≤ (√(K/√n))^2*n := by
    rw [Real.sq_sqrt hp.le]
    apply ha.trans
    conv_rhs => rhs; rw [← hs,pow_two]
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : √n ≠ 0)]
    exact le_mul_of_one_le_right hk.le (Real.one_le_sqrt.mpr hn)
  have hv := ht.test (Real.sqrt_pos.mpr hp) ho hl
  rw [Real.sq_sqrt hp.le] at hv
  apply (mul_le_mul_of_nonneg_left hv hn'.le).trans_eq
  rw [← mul_div_mul_comm,← pow_two,hs,mul_div_cancel₀ _ hn'.ne']

lemma div_sqrt_le {N a : ℕ} (hn : 0 < N) (hb : 0 ≤ b) (ha : a ≤ 50) :
    b / √(N:ℝ) ≤ b * eps N ^ a := by
  have he := eps_sqrt hn
  rw [div_eq_mul_inv,show (√(N:ℝ))⁻¹ = eps N ^ 50 from
    (inv_eq_of_mul_eq_one_right he)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (eps_pos hn).le (eps_le hn) ha) hb


end Bulk

end Subthree
