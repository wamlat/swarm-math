import Subthree.CellRare

/-! Multiply a normalized discrepancy by its cell probability to return to unnormalized moments. -/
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

omit [∀ i, Fintype (I i)] in
lemma weighted_condition (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (E : Event W) (i : ℕ) (f : Mask W) :
    moment (μ i) (x i) ((restrict E f).f i) =
      (μ i).mean (mark E i) • moment (condition μ E i) (x i) (f.f i) := by
  simpa only [moment,restrict,mul_smul] using
    vector_condition μ (fun i w => f.f i w • x i w) E i

lemma finite_eq (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (E : Event W) (z : Seq (Cols I)) (i : ℕ) (f : Mask W) :
    finiteLoss μ x E z i (f.f i) =
      ‖moment (μ i) (x i) ((restrict E f).f i) -
        (μ i).mean ((restrict E f).f i) • z.val i‖^2 / (μ i).mean (mark E i) := by
  have he : (μ i).mean ((restrict E f).f i) =
      (μ i).mean (mark E i) * (condition μ E i).mean (f.f i) :=
    (condition_density μ E i).test _
  rw [finiteLoss,he,weighted_condition μ x E i f,mul_smul,← smul_sub,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rcases ((μ i).mean_nonneg (mark_nn E i)).eq_or_lt with h|h
  · simp [← h]
  field_simp

lemma scaled_distance (y z : Seq (Cols I)) {g : ℕ → ℝ} (hg : Tendsto g U (𝓝 a)) :
    Tendsto (fun i => ‖y.val i - g i • z.val i‖^2) U
      (𝓝 (‖Ultra.image y - a • Ultra.image z‖^2)) := by
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  exact (((image_norm y).pow 2).sub ((hg.mul (image_inner y z)).const_mul 2)).add
    ((hg.pow 2).mul ((image_norm z).pow 2))


end Cells

end Subthree.Frob
