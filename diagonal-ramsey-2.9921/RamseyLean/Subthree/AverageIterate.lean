import Subthree.AveragePeel

/-! Uniform comparison of the tuple product with the independent mean profile for every test taking values in the unit interval. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

variable {u : (Fin k → W) → ℝ} {z : V → ℝ}

theorem Regular.iterate (h : Regular ν K μ ε) (he : 0 ≤ ε)
    (hr : Range K M) (hm : 1 ≤ M)
    (hl : 0 ≤ L) (hz : ∀ i, |z i| ≤ L) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) :
    (draws k μ).mean u * ν.mean (fun i => z i * profile K μ i ^ k) ≤
      observed ν μ K z u + k*L*M^k*ε := by
  have hm₀ := zero_le_one.trans hm
  induction k generalizing z L with
  | zero =>
    unfold observed integrand
    simp [Weights.mean_right]
  | succ k ih =>
    have hx (i : V) : |z i * profile K μ i| ≤ L*M := by
      rw [abs_mul,abs_of_nonneg (hr.profile μ i).1]
      exact mul_le_mul (hz i) (hr.profile μ i).2 (hr.profile μ i).1 hl
    have ht := ih (mul_nonneg hl hm₀) hx (first_range μ hu)
    have hg (i : V) : z i * profile K μ i ^ (k+1) =
        z i * profile K μ i * profile K μ i ^ k := by rw [pow_succ',mul_assoc]
    simp only [hg,Coupling.draws_cons_mean]
    refine ht.trans ?_
    have hp := h.peel he hr hm₀ hl hz hu
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (Nat.le_succ k)) hl) he
    push_cast
    rw [pow_succ] at hs ⊢
    linarith only [hp,hs]

end Averaging

end Subthree
