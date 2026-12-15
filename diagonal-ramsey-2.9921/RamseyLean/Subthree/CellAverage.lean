import Subthree.CellNull

/-! The norm of the limiting cell average is computed by the conditional Gram kernel. -/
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

variable {E : Event W} (h : HasMoments μ x)

lemma average_lim (hp : 0 < prob μ E) :
    Tendsto (fun i => ‖meanVec (condition μ E i) (x i)‖) U (𝓝 ‖average h E‖) := by
  rw [average,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
  apply ((prob_lim μ E).inv₀ hp.ne' |>.mul (image_norm (h.weighted (indicator E)))).congr'
  filter_upwards [(prob_lim μ E).eventually (lt_mem_nhds hp)] with i hi
  change ((μ i).mean (mark E i))⁻¹ * ‖moment (μ i) (x i) (mark E i)‖ = _
  rw [vector_condition μ x E,norm_smul,Real.norm_eq_abs,abs_of_pos hi,
    inv_mul_cancel_left₀ hi.ne']

lemma gram_lim (A : Type) [Fintype A] [DecidableEq A] (hp : 0 < prob μ E) :
    Tendsto (fun i => gramMoment (condition μ E i) (x i) (Fintype.card A)) U
      (𝓝 (‖average (h.rows A) E‖^2)) := by
  apply ((average_lim (h.rows A) hp).pow 2).congr'
  apply Eventually.of_forall
  intro i
  simp only [mean_square,gramMoment,Weights.avg,kernel,rowPower,tensors,same,word_inner,prod_const,card_univ]

def Uniform (h : HasMoments μ x) (M : ℝ) :=
  ∀ E : Event W, ‖average h E‖ ≤ M

theorem uniform_of_exponential (ha : 0 < a) (hb : 0 < b)
    (he : ∀ E : Event W, 0 < prob μ E → ∀ᶠ i in U,
      (condition μ E i).avg (fun v w => exp (a * |kernel (x i) v w|)) ≤ b) :
    Uniform (h.rows Bool) (√(Weighted.momentBound a b 2)) := by
  intro E
  rcases (prob_nn μ E).eq_or_lt with hp|hp
  · simp only [average,← hp,_root_.inv_zero,zero_smul,norm_zero]
    exact Real.sqrt_nonneg _
  have he' := gram_lim h Bool hp
  rw [Fintype.card_bool] at he'
  have hv : ‖average (h.rows Bool) E‖^2 ≤ Weighted.momentBound a b 2 := by
    apply le_of_tendsto he'
    filter_upwards [he E hp] with i hi
    simpa only [gramMoment,sq_abs] using Residual.absolute_moments ha hi 2
  exact Real.le_sqrt (norm_nonneg _) (by unfold Weighted.momentBound; positivity) |>.mpr hv


end Cells

end Subthree.Frob
