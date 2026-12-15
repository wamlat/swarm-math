import Subthree.MaskedResponse
import Subthree.OverlapMoments

/-! Convert an exponential estimate to the linear moment growth in
the definition of a label list. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}

lemma exp_linear {g : W → ℝ} (hg : ∀ i, 0 ≤ g i) (ha : 0 < a)
    (he : μ.mean (fun i => exp (a*g i)) ≤ exp 1) {p : ℕ} (hp : 0 < p) :
    μ.mean (fun i => g i ^ p) ≤ (exp 1 / a * p)^p := by
  have hv : μ.mean (fun i => exp (a*|g i|)) ≤ exp 1 := by
    simpa only [abs_of_nonneg (hg _)] using he
  have hb := Weighted.moment_of_exp ha hv p
  simp only [abs_of_nonneg (hg _)] at hb
  apply hb.trans
  rw [Weighted.momentBound,div_mul_eq_mul_div,div_pow,mul_pow,mul_comm (exp 1 ^ p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (p.factorial : ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  exact mul_le_mul hh (le_self_pow₀ (Real.one_le_exp zero_le_one) hp.ne') (exp_pos _).le
    (by positivity)

end Subthree.Frob
