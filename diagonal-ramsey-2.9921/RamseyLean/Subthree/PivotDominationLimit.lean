import Subthree.PivotLogCost

/-! Transfer mean-square and probability estimates to every tuple law of uniformly bounded density. -/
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

variable {σ : ∀ i, Weights (W i)} {D : ℝ}

lemma change_mean_zero (hd : ∀ᶠ i in U, Ent.Density (σ i) (μ i) D)
    (hn : ∀ i w, 0 ≤ f i w) (h : Tendsto (fun i => (μ i).mean (f i)) U (𝓝 0)) :
    Tendsto (fun i => (σ i).mean (f i)) U (𝓝 0) := by
  have he := h.const_mul (Real.exp D)
  rw [mul_zero] at he
  apply squeeze_zero' (.of_forall fun i => (σ i).mean_nonneg (hn i)) _ he
  filter_upwards [hd] with i hi
  unfold Weights.mean
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi.bound _) (hn _ _)

lemma change_energy (hd : ∀ᶠ i in U, Ent.Density (σ i) (μ i) D)
    (h : Tendsto (fun i => Weighted.energy (μ i) (f i)) U (𝓝 0)) :
    Tendsto (fun i => Weighted.energy (σ i) (f i)) U (𝓝 0) :=
  change_mean_zero (f := fun i w => f i w ^ 2) hd (fun _ _ => sq_nonneg _) h

lemma InProb.dominate (h : InProb μ f) (hd : ∀ᶠ i in U, Ent.Density (σ i) (μ i) D) :
    InProb σ f := by
  intro ε he
  let A : Event W := fun i => {w | ε ≤ |f i w|}
  have ht := prob_lim μ A
  rw [show prob μ A = 0 from h _ he] at ht
  exact tendsto_nhds_unique (prob_lim σ A) (change_mean_zero hd (mark_nn A) ht)


end Cells

end Subthree.Frob
