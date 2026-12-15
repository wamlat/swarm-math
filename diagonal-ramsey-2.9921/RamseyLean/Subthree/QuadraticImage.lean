import Subthree.QuadraticGrowth

/-! A bounded linear image preserves directional moment estimates.
Row multipliers of absolute value at most one cost nothing. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma SG.mask (h : SG μ x n k C) (g : W → ℝ) (hg : ∀ w, |g w| ≤ 1) :
    SG μ (fun w => g w • x w) n k C := by
  refine ⟨h.power,h.one,?_,?_,?_⟩
  · obtain ⟨S,hs,he⟩ := h.support
    exact ⟨S,hs,fun w j hj => by simp [he w j hj]⟩
  · intro w
    rw [norm_smul,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hg w)) 2).trans (h.length w)
  intro v s
  refine le_trans (μ.mean_mono ?_) (h.directions v s)
  intro w
  simp only [real_inner_smul_left,pow_mul,mul_pow]
  have hh : (g w ^ 2)^s ≤ 1 := pow_le_one₀ (sq_nonneg (g w)) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hg w))
  exact mul_le_of_le_one_left (by positivity) hh

lemma SG.transform (h : SG μ x n k C) (M : Matrix J I ℝ)
    (hd : 0 ≤ D) (hop : Op M D) (hs : Occupies (fun w => M*x w) n m) :
    SG μ (fun w => M*x w) n m (C*(1+D^2)) := by
  have hc := zero_le_one.trans h.one
  refine ⟨h.power,one_le_mul_of_one_le_of_one_le h.one
    (le_add_of_nonneg_right (sq_nonneg _)),hs,?_,?_⟩
  · intro w
    apply (pow_le_pow_left₀ (norm_nonneg _) (hop (x w)) 2).trans
    rw [mul_pow]
    have ht := mul_le_mul_of_nonneg_left (h.length w) (sq_nonneg D)
    nlinarith only [ht,mul_nonneg hc (Real.sqrt_nonneg (n:ℝ))]
  intro v s
  simp only [move_left]
  apply (h.directions _ _).trans
  have hv := pow_le_pow_left₀ (norm_nonneg _) (hop.transpose hd v) 2
  rw [mul_pow] at hv
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*s)).trans
  nlinarith only [show 0 ≤ C*s*‖v‖^2 by positivity]

end Quad
end Subthree.Frob
