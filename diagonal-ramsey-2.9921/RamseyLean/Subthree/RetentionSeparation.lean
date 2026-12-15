import Subthree.RetentionBlockEstimate

/-! The linear block has a small directional variance relative to the energy of the other block. The same separation holds under every fixed positive-mass conditioning. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

def Separated (μ : ∀ i, Weights (W i)) (y : ∀ i, W i → Vec (I i))
    (z : ∀ i, W i → Vec (J i)) :=
  ∃ b : ℕ → ℝ, (∀ᶠ i in U, 0 ≤ b i ∧ Variance (μ i) (z i) (b i)) ∧
    Tendsto (fun i => b i * (μ i).mean (fun w => ‖y i w‖^2)) U (𝓝 0)

lemma Separated.restrict (hs : Separated μ y z) {E : Event W} (hp : 0 < prob μ E) :
    Separated (condition μ E) y z := by
  obtain ⟨c,hc⟩ := positive_density hp
  obtain ⟨d,hd,ht⟩ := hs
  refine ⟨fun i => exp c * d i,?_,?_⟩
  · filter_upwards [hc,hd] with i hi hi'
    exact ⟨mul_nonneg (exp_pos _).le hi'.1,dominated_variance hi hi'.2⟩
  have hu := ht.const_mul (exp c * exp c)
  rw [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [hd] with i hi
    exact mul_nonneg (mul_nonneg (exp_pos _).le hi.1)
      ((condition μ E i).mean_nonneg fun _ => sq_nonneg _)
  filter_upwards [hc,hd] with i hi hi'
  exact (mul_le_mul_of_nonneg_left (dominated_mean hi (fun w => ‖y i w‖^2)
    (fun _ => sq_nonneg _)) (mul_nonneg (exp_pos c).le hi'.1)).trans_eq (by ring)

theorem Separated.distance (hs : Separated μ y z) :
    Tendsto (fun i => dist (meanVec (μ i) (fun w => two (pairVec (y i w) (z i w))))
      (meanVec (μ i) (fun w => independent (y i w) (z i w)))) U (𝓝 0) := by
  obtain ⟨d,hd,ht⟩ := hs
  have hu := ht.const_mul 2
  rw [mul_zero] at hu
  have hv := squeeze_zero' (Eventually.of_forall fun i => sq_nonneg
    (dist (meanVec (μ i) (fun w => two (pairVec (y i w) (z i w))))
      (meanVec (μ i) (fun w => independent (y i w) (z i w)))))
    (hd.mono fun i hi => off_bound (y i) hi.2 hi.1) hu
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hv.sqrt

end Subthree.Frob.Residual.Retain
