import Subthree.CellEnvelope

/-! A label of zero limiting probability contributes no mass-weighted squared error, including the effects of conditional normalization. -/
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

def finiteLoss (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (E : Event W) (z : Seq (Cols I)) (i : ℕ) (f : W i → ℝ) :=
  (μ i).mean (mark E i) * ‖moment (condition μ E i) (x i) f -
    (condition μ E i).mean f • z.val i‖^2

lemma rare_moment (h : HasMoments μ x) {E : Event W} (hp : prob μ E = 0)
    {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) :
    Tendsto (fun i => (μ i).mean (mark E i) * ‖moment (condition μ E i) (x i) (f.f i)‖^2)
      U (𝓝 0) := by
  have he := ((prob_lim μ E).pow 2).mul (h 2).converges
  rw [hp,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  apply squeeze_sq _ (Eventually.of_forall fun _ => le_rfl)
  apply squeeze_sq he
  filter_upwards [hf] with i hi
  rw [← pow_mul]
  exact rare_fourth μ x E i hi

lemma rare_loss (h : HasMoments μ x) {E : Event W} (hp : prob μ E = 0)
    {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) (z : Seq (Cols I)) :
    Tendsto (fun i => finiteLoss μ x E z i (f.f i)) U (𝓝 0) := by
  have ht := ((rare_moment h hp hf).add ((prob_lim μ E).mul ((image_norm z).pow 2))).const_mul 2
  rw [hp,zero_mul,zero_add,mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i => mul_nonneg ((μ i).mean_nonneg (mark_nn E i)) (sq_nonneg _)) _
  filter_upwards [hf] with i hi
  have he : |(condition μ E i).mean (f.f i)| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul,abs_of_nonneg ((condition μ E i).nonneg _)]
    exact (condition μ E i).mean_le hi
  simp only [← mul_add,mul_left_comm (2:ℝ) ((μ i).mean _)]
  apply mul_le_mul_of_nonneg_left _ ((μ i).mean_nonneg (mark_nn E i))
  apply le_trans _ (Weighted.Pivot.twice_sq _ _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) he) _


end Cells

end Subthree.Frob
