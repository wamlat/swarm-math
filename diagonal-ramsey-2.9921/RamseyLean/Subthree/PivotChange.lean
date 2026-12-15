import Subthree.PivotError
import Subthree.Density

/-! Exponential bounds for density changes, including independent lists and relative entropy. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

lemma transfer (d : Density σ μ D) {f : W → ℝ} (hf : ∀ i, 0 ≤ f i) :
    σ.mean f ≤ exp D * μ.mean f := by
  unfold Weights.mean
  rw [mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (d.bound i) (hf i)).trans_eq
    (mul_assoc _ _ _)

lemma transfer_list (d : Density σ μ D) {f : (Fin k → W) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (draws k σ).mean f ≤ exp D ^ k * (draws k μ).mean f := by
  unfold Weights.mean
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have he : (draws k σ).mass x ≤ exp D ^ k * (draws k μ).mass x := by
    simpa only [draws,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun i _ => σ.nonneg (x i)) (fun i _ => d.bound (x i))
  exact (mul_le_mul_of_nonneg_right he (hf x)).trans_eq (mul_assoc _ _ _)

lemma relative (d : Density σ μ D) (hd : AC σ μ) : KL σ μ ≤ D := by
  rw [KL,← σ.mean_const D]
  apply σ.mean_except
  intro i hi
  have he := Real.log_le_log hi (d.bound i)
  rw [Real.log_mul (exp_pos _).ne' (hd i hi).ne',Real.log_exp] at he
  exact sub_le_iff_le_add.mpr he

lemma entropy_tilt (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    {x : Fin k → W} {ρ : Weights V} (hd : DensityLaw ν ρ (tilt L r t x)) :
    KL ρ ν ≤ k * log 4 := by
  apply relative _ hd.ac
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)),?_⟩
  intro y
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/2:ℝ)^k)
  have hl := (ν.mean_const ((1/2:ℝ)^k)).symm.le.trans
    (ν.mean_mono fun z => (tilt_bounds h ht x z).1)
  apply (mul_le_mul_of_nonneg_left hl (ρ.nonneg y)).trans
  rw [← hd.masses,mul_right_comm,← mul_pow]
  norm_num
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (tilt_bounds h ht x y).2 (ν.nonneg y)

end Pivot
end Subthree.Weighted

