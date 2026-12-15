import Subthree.PivotChange

/-! Entropy costs a fixed exponential factor per pivot, with no dependence on the cell in the base. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def base (u δ : ℝ) := exp (C u δ * log 4)
def price (u δ c : ℝ) := exp (c/4) * (1+3*exp (C u δ))

lemma pay (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    {x : Fin k → W} {ρ : Weights V} (hd : DensityLaw ν ρ (tilt L r t x)) :
    μ.mean (fun i => exp (c/4) * (1+exp ((c/2)*ρ.mean (L i)))) ≤
      price u δ c * base u δ ^ k := by
  have he := h.tests.exponential ρ hd.ac
  simp only [exp_sub,div_eq_mul_inv,Weights.mean_right] at he
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he
  have hb : exp (B u δ ρ ν) ≤ exp (C u δ) * base u δ ^ k := by
    rw [base,← exp_nat_mul,← exp_add,Real.exp_le_exp]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left (entropy_tilt h ht hd) h.tests.const.le]
  have h1 : 1 ≤ base u δ ^ k := one_le_pow₀ (Real.one_le_exp_iff.mpr
    (mul_nonneg h.tests.const.le (Real.log_nonneg (by norm_num))))
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,price,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add h1 (he.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))

end Pivot
end Subthree.Weighted

