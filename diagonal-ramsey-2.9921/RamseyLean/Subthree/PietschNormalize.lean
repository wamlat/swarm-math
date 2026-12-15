import Subthree.PietschDirection

/-! Normalize a positive denominator and test the norm of the weighted column average by a unit vector. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

lemma norm_direction (x : Vec I) : ∃ u : Vec I, ‖u‖ ≤ 1 ∧ ⟪u,x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp,by simp [hx]⟩
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,inv_mul_cancel_left₀ hp.ne']

theorem normalize {r : V → ℝ} (hD : 0 < D) (hr : ∀ y, D ≤ r y) (hm : ν.mean r ≤ 2*D)
    (h : ∀ u : Vec I, ‖u‖ ≤ 1 → ν.mean (fun y => ⟪u,z y⟫^2/r y) ≤ 2*D) :
    ∃ γ : Weights V, Ent.AC γ ν ∧ (∀ y, ν.mass y ≤ 2*γ.mass y) ∧
      ∀ f : V → ℝ, ‖Tensor.moment ν z f‖^2 ≤ (2*D)^2 * γ.mean (fun y => f y ^ 2) := by
  have hp (y) := hD.trans_le (hr y)
  obtain ⟨γ,hγ⟩ := Ent.densityLaw ν (fun y => (hp y).le)
  refine ⟨γ,hγ.ac,fun y => ?_,fun f => ?_⟩
  · apply le_of_mul_le_mul_right _ hD
    calc
      _ ≤ ν.mass y * r y := mul_le_mul_of_nonneg_left (hr y) (ν.nonneg _)
      _ = γ.mass y * ν.mean r := hγ.masses y
      _ ≤ γ.mass y * (2*D) := mul_le_mul_of_nonneg_left hm (γ.nonneg _)
      _ = _ := by ring
  obtain ⟨u,hu,he⟩ := norm_direction (Tensor.moment ν z f)
  rw [← he,Tensor.moment_test]
  have hn := γ.mean_nonneg (fun y => sq_nonneg (f y))
  apply (mean_dominated ν (fun y => mul_nonneg (hp y).le (sq_nonneg (f y)))
    (fun y => div_nonneg (sq_nonneg ⟪u,z y⟫) (hp y).le) (fun y => by
      rw [mul_pow]; exact le_of_eq (by field_simp [(hp y).ne']))).trans
  rw [hγ.test]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hm hn) (h u hu)
    (ν.mean_nonneg fun y => div_nonneg (sq_nonneg _) (hp y).le) (by positivity)).trans_eq
      (by ring)


end Pietsch

end Subthree
