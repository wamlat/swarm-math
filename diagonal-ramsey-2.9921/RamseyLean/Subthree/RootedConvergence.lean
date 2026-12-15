import Subthree.RootedLevels

/-! Predictions converge in Hilbert norm as finite observations are refined. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (e : ∀ i, I i × J i ≃ K i) (h : HasMoments μ x) (g : HasMoments μ y)

lemma displacement_bound {Q P : Level W} (hp : P ≤ Q) :
    dist (prediction e h g Q) (prediction e h g P) ≤ √(deficit h P + deficit g P) := by
  rw [dist_eq_norm]
  exact le_sqrt_of_sq_le ((gain_mixed e h g hp).trans (add_le_add (gain_le h Q P) (gain_le g Q P)))

theorem converges : ∃ v, Tendsto (prediction e h g) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [CauchySeq,Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  have hv := ((deficit_zero h).add (deficit_zero g)).sqrt
  rw [add_zero,Real.sqrt_zero] at hv
  obtain ⟨P,hP⟩ := (hv.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨Metric.ball (prediction e h g P) (ε/2),?_,?_⟩
  · change ∀ᶠ w in map (prediction e h g) atTop, w ∈ Metric.ball (prediction e h g P) (ε/2)
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop P] with Q hQ
    exact Metric.mem_ball.mpr ((displacement_bound e h g hQ).trans_lt hP)
  intro u hu v hv
  have h₁ := Metric.mem_ball.mp hu
  have h₂ := Metric.mem_ball.mp hv
  exact (dist_triangle_right _ _ (prediction e h g P)).trans_lt (by linarith only [h₁,h₂])

end Subthree.Frob.Tensor.Rooted
