import Subthree.SelectTwoCosts

/-! A selection criterion for convergence in probability along the common graph filter. -/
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

def InProb (μ : ∀ i, Weights (W i)) (f : ∀ i, W i → ℝ) :=
  ∀ ε : ℝ, 0 < ε → prob μ (fun i => {w | ε ≤ |f i w|}) = 0

theorem InProb.of_selection (hq : ∀ i w, 0 ≤ q i w)
    (he : ∀ i w, 0 ≤ e i w) (hb : Bounded fun i => (μ i).mean (q i))
    (ht : Tendsto (fun i => (μ i).mean (e i)) U (𝓝 0))
    (h : ∀ w : ∀ i, W i, Bounded (fun i => q i (w i)) →
      Tendsto (fun i => e i (w i)) U (𝓝 0) →
      Tendsto (fun i => f i (w i)) U (𝓝 0)) : InProb μ f := by
  intro ε hε
  by_contra hn
  obtain ⟨w,hw,hv,hu⟩ := select_two (lt_of_le_of_ne (prob_nn _ _) (Ne.symm hn)) hq he hb ht
  have hl := (h w hv hu).abs
  rw [abs_zero] at hl
  obtain ⟨i,hi,ht'⟩ := (hw.and (hl.eventually (gt_mem_nhds hε))).exists
  exact ht'.not_ge hi

theorem InProb.of_energy (h : Tendsto (fun i => Weighted.energy (μ i) (f i)) U (𝓝 0)) :
    InProb μ f := by
  apply InProb.of_selection (q := fun _ _ => 0) (e := fun i w => f i w ^ 2)
    (fun _ _ => le_rfl) (fun _ _ => sq_nonneg _) _ h
  · intro _ _ he
    exact squeeze_sq he (Eventually.of_forall fun _ => le_rfl)
  simp only [Weights.mean_const]
  exact of_limit tendsto_const_nhds


end Cells

end Subthree.Frob
