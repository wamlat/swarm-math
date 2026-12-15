import Subthree.PivotProbability

/-! Preserve the mass, score and entropy errors simultaneously inside an event of positive probability. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

theorem InProb.of_three {a b c : ∀ i, W i → ℝ} (hq : ∀ i w, 0 ≤ q i w)
    (hb : Bounded fun i => (μ i).mean (q i))
    (ha : Tendsto (fun i => Weighted.energy (μ i) (a i)) U (𝓝 0))
    (hd : Tendsto (fun i => Weighted.energy (μ i) (b i)) U (𝓝 0))
    (hc : Tendsto (fun i => Weighted.energy (μ i) (c i)) U (𝓝 0))
    (h : ∀ w : ∀ i, W i, Bounded (fun i => q i (w i)) →
      Tendsto (fun i => a i (w i)) U (𝓝 0) →
      Tendsto (fun i => b i (w i)) U (𝓝 0) →
      Tendsto (fun i => c i (w i)) U (𝓝 0) →
      Tendsto (fun i => f i (w i)) U (𝓝 0)) : InProb μ f := by
  let e := fun i w => (a i w)^2 + (b i w)^2 + (c i w)^2
  have ht : Tendsto (fun i => (μ i).mean (e i)) U (𝓝 0) := by
    simpa only [Weighted.energy,e,Weights.mean_add,add_zero] using (ha.add hd).add hc
  apply InProb.of_selection hq (fun i w => by unfold e; positivity) hb ht
  intro w hw he
  apply h w hw
  · exact squeeze_sq he (.of_forall fun i =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  · exact squeeze_sq he (.of_forall fun i =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  exact squeeze_sq he (.of_forall fun i =>
    le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))


end Cells

end Subthree.Frob
