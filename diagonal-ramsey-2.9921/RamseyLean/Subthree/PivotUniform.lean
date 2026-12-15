import Subthree.PivotFinite

/-! A scale threshold uniform in the two finite spaces, with the density cost absent from the final bound. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

theorem uniform (hC : 0 < C u δ) (ht : safe u δ c t) (D : ℝ)
    (ha : base u δ < a) :
    ∀ᶠ r : ℝ in atTop, ∀ {W V : Type} [Fintype W] [Fintype V]
      {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {n : ℝ},
      Input μ ν L n r u δ c → Density σ μ D → mgf σ ν L r c t < a := by
  have hb : 1 ≤ base u δ := Real.one_le_exp_iff.mpr
    (mul_nonneg hC.le (Real.log_nonneg (by norm_num)))
  obtain ⟨k,hk⟩ := prefix_negligible u δ c D hb ha
  have he := (noise_small u δ c t D k).const_mul (second u δ D k)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with r hr
  intro W V _ _ μ σ ν L n h d
  have hs := (finite h ht d k).trans_lt ((add_lt_add_right hr _).trans hk)
  exact lt_of_not_ge fun he => hs.not_ge
    (pow_le_pow_left₀ (zero_le_one.trans (hb.trans ha.le)) he k)

end Pivot
end Subthree.Weighted

