import Subthree.PatternNegative

/-! Transfer the exceptional mass to the original columns and control its contribution against the negative part. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

variable {γ : Weights V} {law : Weights Z} {E : Z → V → Prop}
open Sampling

lemma transfer (hp : Pietsch.Control σ ν γ L b) (he : risk law γ E ≤ a) :
    risk law ν E ≤ 2*a := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [risk,risk,← Weights.mean_scale]
  apply law.mean_mono
  intro v
  unfold Weights.mean
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp.half y) (hit_mem _).1

lemma negative_bad (hp : Pietsch.Control σ ν γ L b) (he : risk law γ E ≤ a) :
    (law.mean fun v => ν.mean fun y => hit (E v y)*negative σ L y) ≤ b*√a := by
  let q := fun y => law.mean fun v => hit (E v y)
  have hq : UnitTest q := fun y =>
    ⟨law.mean_nonneg fun _ => (hit_mem _).1,law.mean_le fun _ => (hit_mem _).2⟩
  have ha : γ.mean q ≤ a := by
    rw [risk,law.mean_comm γ] at he
    exact he
  rw [law.mean_comm ν (fun v y => hit (E v y)*negative σ L y)]
  simp only [Weights.mean_right]
  exact (negative_bound hp hq).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) hp.pos.le)


end Pattern

end Subthree
