import Subthree.PivotNoise

/-! Finite repeated-pivot inequality with all dependence on the list length and the density change explicit. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def second (u δ D : ℝ) (k : ℕ) := (exp D * rowBudget u δ)^k

theorem finite (h : Input μ ν L n r u δ c) (ht : safe u δ c t)
    (d : Density σ μ D) (k : ℕ) :
    mgf σ ν L r c t ^ k ≤ exp D * (price u δ c * base u δ ^ k) +
      1 + second u δ D k * noise u δ c t D k r := by
  have hp : 0 < second u δ D k := by unfold second rowBudget; positivity
  apply (lower σ ν L r c t k).trans
  apply ((draws k σ).mean_mono (conditional h ht.1 d hp)).trans
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_const,Weights.mean_right,
    Weights.mean_scale]
  exact add_le_add (add_le_add_right (by
    rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    exact price_square h ht d k) _)
    (mul_le_mul_of_nonneg_left (noise_bound h ht.1 d k) hp.le)

lemma prefix_negligible (u δ c D : ℝ) (hb : 1 ≤ base u δ) {a : ℝ}
    (ha : base u δ < a) :
    ∃ k : ℕ, exp D * (price u δ c * base u δ ^ k) + 1 + 1 < a ^ k := by
  have hp := zero_lt_one.trans_le hb
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr ha)).eventually
    (eventually_gt_atTop (exp D * price u δ c + 2))).exists
  rw [div_pow,lt_div_iff₀ (pow_pos hp _)] at hk
  exact ⟨k,by linarith only [hk,one_le_pow₀ (n := k) hb]⟩

end Pivot
end Subthree.Weighted

