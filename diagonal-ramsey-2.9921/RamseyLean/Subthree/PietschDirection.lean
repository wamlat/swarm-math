import Subthree.PietschStep

/-! A rank-one perturbation of an optimizer gives one weighted denominator for every direction. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

lemma step_size (f : V → ℝ) (hD : 0 < D) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ y, t*f y ^ 2 ≤ D^2 := by
  let b := ∑ y, f y ^ 2
  have hb : 0 ≤ b := sum_nonneg fun i _ => sq_nonneg _
  have hd : 0 < D^2+b := by positivity
  refine ⟨D^2/(D^2+b), by positivity, (div_le_one hd).mpr (le_add_of_nonneg_right hb),
    fun y => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _) (mem_univ y)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem direction (hz : ‖Z‖ ≤ 1) (hm : ∀ Y, ‖Y‖ ≤ 1 → width ν z Y ≤ width ν z Z)
    (hD : 0 < D) (hu : ‖u‖ ≤ 1) :
    ν.mean (fun y => ⟪u,z y⟫^2/(‖Z*z y‖+D)) ≤ 2*width ν z Z := by
  obtain ⟨t,ht,ht',hb⟩ := step_size (fun y => ⟪u,z y⟫) hD
  obtain ⟨Y,hy,he⟩ := gram_mix hz hu (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.le,ht'⟩)
  have h := ν.mean_mono fun y => length_step (norm_nonneg _) (norm_nonneg _) hD
    ⟨ht.le,ht'⟩ (hb y) (he (z y))
  rw [Weights.mean_scale,Weights.mean_scale,Weights.mean_sub,Weights.mean_scale] at h
  apply le_of_mul_le_mul_left _ ht
  have h' := hm Y hy
  unfold width at *
  linarith only [h,h']


end Pietsch

end Subthree
