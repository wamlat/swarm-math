import Subthree.FiniteTails

/-! Section 6. The subgaussian projection condition and the uniform
moments of the squared scalar products used in the quadratic terms. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted
open scoped RealInnerProductSpace Topology

namespace Arrays
variable {W V E : Type} [Fintype W] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Weights W} {ν : Weights V} {n k c A : ℝ} {a : W → E} {b : V → E}

def score (n : ℝ) (a : W → E) (h : E) (i : W) := n * ⟪a i,h⟫^2

structure Subgaussian (μ : Weights W) (a : W → E) (n k c A : ℝ) : Prop where
  finite : FiniteDimensional ℝ E
  power : 0 < n
  size : 0 < k
  rate : 0 < c
  budget : 0 ≤ A
  dim : (Module.finrank ℝ E : ℝ) ≤ k*n
  bounded : ∀ i, ‖a i‖ ≤ k
  tail : ∀ h : E, ‖h‖ = 1 → ∀ t : ℝ, 0 ≤ t →
    above μ (fun i => √n * |⟪a i,h⟫|) t ≤ A * exp (-(c*t^2))

structure Regular (μ : Weights W) (a : W → E) (n k B : ℝ) : Prop where
  finite : FiniteDimensional ℝ E
  dim : (Module.finrank ℝ E : ℝ) ≤ k*n
  bounded : ∀ i, ‖a i‖ ≤ k
  fourth : n^2 * μ.avg (fun i j => ⟪a i,a j⟫^4) ≤ B

omit [Fintype W] in
lemma score_nonneg (hn : 0 ≤ n) (a : W → E) (h : E) (i : W) :
    0 ≤ score n a h i := mul_nonneg hn (sq_nonneg _)

lemma unit_tail (ha : Subgaussian μ a n k c A) {h : E} (hh : ‖h‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) : above μ (score n a h) t ≤ A * exp (-(c*t)) := by
  have he (i : W) : t < score n a h i ↔ √t < √n * |⟪a i,h⟫| := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
        Real.sq_sqrt ht]
    simp only [score,mul_pow,Real.sq_sqrt ha.power.le,sq_abs]
  have hu := ha.tail h hh (√t) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ht] at hu
  simpa only [above,he] using hu

theorem unit_exp (ha : Subgaussian μ a n k c A) {h : E} (hh : ‖h‖ = 1) :
    μ.mean (fun i => exp ((c/2)*score n a h i)) ≤ 1+2*A :=
  from_tail ha.rate (unit_tail ha hh)

theorem bounded_exp (ha : Subgaussian μ a n k c A) {h : E} {r : ℝ}
    (hh : ‖h‖ ≤ r) :
    μ.mean (fun i => exp ((c/2/r^2)*score n a h i)) ≤ 1+2*A := by
  by_cases hz : h = 0
  · have := ha.budget
    simp only [hz,score,inner_zero_right,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,exp_zero,Weights.mean_const]
    linarith
  have hp := norm_pos_iff.mpr hz
  have h1 : ‖‖h‖⁻¹ • h‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  apply le_trans _ (unit_exp ha h1)
  apply μ.mean_mono
  intro i
  rw [exp_le_exp,score,score,real_inner_smul_right,mul_pow,inv_pow]
  have hc := ha.rate
  have hn := ha.power
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ c/2) (by positivity)
      (pow_le_pow_left₀ hp.le hh 2)) (by positivity))
  exact le_of_eq (by ring)


theorem score_moment (ha : Subgaussian μ a n k c A) {h : E} {r : ℝ}
    (hr : 0 < r) (hh : ‖h‖ ≤ r) (p : ℕ) :
    μ.mean (fun i => (score n a h i)^p) ≤ momentBound (c/2/r^2) (1+2*A) p := by
  have hc := ha.rate
  have hu := moment_of_exp (by positivity : 0 < c/2/r^2)
    (f := score n a h) (A := 1+2*A) (μ := μ) (by
      simp_rw [fun i => abs_of_nonneg (score_nonneg ha.power.le a h i)]
      exact bounded_exp ha hh) p
  simpa only [fun i => abs_of_nonneg (score_nonneg ha.power.le a h i)] using hu

theorem cross_moment (ha : Subgaussian μ a n k c A) {r : ℝ}
    (ν : Weights V) (hr : 0 < r) (hb : ∀ j, ‖b j‖ ≤ r) (p : ℕ) :
    n^p * μ.mean (fun i => ν.mean (fun j => ⟪a i,b j⟫^(2*p))) ≤
      momentBound (c/2/r^2) (1+2*A) p := by
  rw [μ.mean_comm ν (fun i j => ⟪a i,b j⟫^(2*p)),← Weights.mean_scale]
  apply ν.mean_le
  intro j
  simpa only [score,mul_pow,Weights.mean_scale,pow_mul] using score_moment ha hr (hb j) p

theorem Subgaussian.regular (ha : Subgaussian μ a n k c A) :
    Regular μ a n k (momentBound (c/2/k^2) (1+2*A) 2) := by
  refine ⟨ha.finite,ha.dim,ha.bounded,?_⟩
  rw [Weights.avg_rows]
  exact cross_moment ha μ ha.size ha.bounded 2

end Arrays
end Subthree
