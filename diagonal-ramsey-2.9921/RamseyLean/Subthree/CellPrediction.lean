import Subthree.CellLimits

/-! The sign refinement bounds the mean absolute error in the successive limits. Uniform cell norms control predicted coordinates. -/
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

namespace Level
variable {P Q R : Level W}
variable {h : HasMoments μ x} {p : ℕ → Level W}
  (hp : Exhausts h p b) (hu : Uniform h M)

include hp in
theorem Exhausts.absolute_small (z : Seq (Cols I)) :
    Tendsto (fun k : ℕ × ℕ => (μ k.2).mean fun w => |(p k.1).err h z k.2 w|)
      successive (𝓝 0) := by
  choose e he hb using fun l => (p l).absolute h z hp.upper
  apply (successive_iff (t := e) he).mpr
  have hl := (hp.approaches.const_sub b).const_mul (‖Ultra.image z‖^2)
  rw [sub_self,mul_zero] at hl
  exact squeeze_sq hl (Eventually.of_forall hb)

include hu in
lemma pred_bound (P : Level W) (z : Seq (Cols I)) (i : ℕ) (w : W i) :
    |P.pred h z i w| ≤ ‖Ultra.image z‖ * M :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))

include hu in
lemma fourth_bound (P : Level W) (z : Seq (Cols I)) (i : ℕ) :
    (μ i).mean (fun w => P.err h z i w ^ 4) ≤
      8 * (evaluation (μ i) (x i) (z.val i) 4 + (‖Ultra.image z‖ * M)^4) := by
  have he (w : W i) : P.err h z i w ^ 4 ≤
      8 * (⟪z.val i,x i w⟫^4 + (‖Ultra.image z‖ * M)^4) := by
    rw [err,sub_eq_add_neg]
    apply (Residual.Localize.fourth_add _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add_right
    simpa only [Even.neg_pow (by decide : Even 4),Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ (abs_nonneg _) (pred_bound hu P z i w) 4
  apply ((μ i).mean_mono he).trans_eq
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
  rfl


end Level

end Cells

end Subthree.Frob
