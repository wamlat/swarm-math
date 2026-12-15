import Subthree.WitnessMajorant

/-! Control the negative part on an arbitrary column test by its mass under the Pietsch law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

variable {γ : Weights V}

lemma negative_bound (hp : Pietsch.Control σ ν γ L b) (hg : UnitTest g) :
    ν.mean (fun y => g y * negative σ L y) ≤ b*√(γ.mean g) := by
  let r := fun y => if raw σ L y ≤ 0 then -g y else 0
  have he (y : V) : g y * negative σ L y = raw σ L y * r y := by
    unfold negative r
    split
    · rename_i h
      rw [max_eq_left (neg_nonneg.mpr h)]
      ring
    · rename_i h
      rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge h)),mul_zero,mul_zero]
  have hr : Weighted.energy γ r ≤ γ.mean g := by
    apply γ.mean_mono
    intro y
    dsimp [r]
    split
    · rw [neg_sq,pow_two]
      exact mul_le_of_le_one_right (hg y).1 (hg y).2
    simpa using (hg y).1
  have ht : (ν.mean fun y => g y * negative σ L y) = σ.mean (Ent.action ν L r) := by
    simp only [he,raw]
    unfold Ent.action
    rw [σ.mean_comm ν (fun i y => L i y*r y)]
    simp only [Weights.mean_right]
  have hb := hp.pos
  have hn := γ.mean_nonneg fun y => (hg y).1
  rw [ht]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn]
  exact (Mixed.sq_mean σ _).trans ((hp.test r).trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))

lemma negative_mean (hp : Pietsch.Control σ ν γ L b) :
    ν.mean (negative σ L) ≤ b := by
  simpa only [one_mul,Weights.mean_const,Real.sqrt_one,mul_one] using
    negative_bound hp (g := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)


end Pattern

end Subthree
