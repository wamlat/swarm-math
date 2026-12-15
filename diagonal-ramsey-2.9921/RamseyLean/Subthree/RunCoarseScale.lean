import Subthree.CoarseEstimate

/-! Positive graph cells obey the two scale bounds needed for the finite polar estimates. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

open Weighted

lemma graph_offset (j : Bool) (hp : 0 < prob R.rowWeights T) :
    Tendsto (fun i => (R.pwr i:ℝ) * (R.columnWeights j i).mean (fun v =>
      ((condition R.rowWeights T i).mean fun w => R.normalized j i w v)^2)) U (𝓝 0) := by
  have hl := conditional_offset hp R.pwr_limit (x := R.graphVector j)
    (b := Weighted.cost (s.price j) R.δ R.c) ((R.matrix_input j).mono fun _ hi =>
      ⟨div_pos hi.budget hi.power,(raw_prior hi).variance⟩)
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (Weights.mean_nonneg _ fun _ => sq_nonneg _)) _ hl
  filter_upwards [R.matrix_input j] with i hi
  rw [graphVector,← scaled_offset _ _ _ (hi.power.trans_le hi.low)]
  exact mul_le_mul_of_nonneg_right hi.low (Weights.mean_nonneg _ fun _ => sq_nonneg _)

lemma graph_cov (j : Bool) (hp : 0 < prob R.rowWeights T) :
    ∀ᶠ i in U, (R.pwr i:ℝ) * ‖encode (condition R.rowWeights T i) (R.columnWeights j i)
      (R.normalized j i) * (encode (condition R.rowWeights T i) (R.columnWeights j i)
      (R.normalized j i))ᵀ‖ ≤ 1+R.cellRadius j := by
  have ht := gram_lim (R.graph_moments j) Bool hp
  rw [Fintype.card_bool] at ht
  have hc := R.graph_uniform j T
  have hb := R.cellRadius_nn j
  have he := pow_lt_pow_left₀ (lt_add_of_pos_of_le zero_lt_one hc)
    (norm_nonneg _) (by decide : 2 ≠ 0)
  filter_upwards [R.matrix_input j,ht.eventually (gt_mem_nhds he)] with i hi hv
  apply (mul_le_mul_of_nonneg_right hi.low (norm_nonneg _)).trans
  unfold normalized
  rw [scaled_covariance _ _ _ (hi.power.trans_le hi.low)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,encode_inner,← Weights.avg_rows]
  simpa only [gramMoment,pow_two] using! hv.le

end Subthree.Run
