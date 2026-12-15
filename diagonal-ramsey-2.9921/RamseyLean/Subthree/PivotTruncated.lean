import Subthree.RunPivotCharge

/-! Convergence in probability gives a vanishing expectation of truncated absolute errors. -/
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

def trunc (f : ∀ i, W i → ℝ) (i : ℕ) (w : W i) := min 1 |f i w|

omit [∀ i, Fintype (W i)] in
lemma trunc_nn (f : ∀ i, W i → ℝ) (i : ℕ) (w : W i) : 0 ≤ trunc f i w :=
  le_min zero_le_one (abs_nonneg _)

lemma InProb.truncated (h : InProb μ f) :
    Tendsto (fun i => (μ i).mean (trunc f i)) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := half_pos he
  let A : Event W := fun i => {w | ε/2 ≤ |f i w|}
  have ht := prob_lim μ A
  rw [show prob μ A = 0 from h _ hp] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((μ i).mean_nonneg (trunc_nn f i))]
  have hu (w : W i) : trunc f i w ≤ ε/2 + mark A i w := by
    unfold mark
    split
    · exact (min_le_left _ _).trans (le_add_of_nonneg_left hp.le)
    · next hw =>
      rw [add_zero]
      exact (min_le_right _ _).trans (le_of_not_ge hw)
  apply ((μ i).mean_mono hu).trans_lt
  rw [Weights.mean_add,Weights.mean_const]
  linarith only [hi]

omit [∀ i, Fintype (W i)] in
lemma untruncate {w : ∀ i, W i} (ht : Tendsto (fun i => trunc f i (w i)) U (𝓝 0)) :
    Tendsto (fun i => f i (w i)) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min zero_lt_one he))] with i hi
  rw [Real.dist_eq,sub_zero]
  have hh : |f i (w i)| < 1 :=
    (min_lt_iff.mp (lt_min_iff.mp hi).1).resolve_left (lt_irrefl _)
  exact (min_eq_right hh.le).symm.trans_lt (lt_min_iff.mp hi).2

end Cells

end Subthree.Frob
