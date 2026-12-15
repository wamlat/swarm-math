import Subthree.WickInner

/-! The candidate variance is a pairing of cell covariances. It is nonnegative and bounded independently of the labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

lemma total_pair (h : HasMoments μ x) (E F : Event W) :
    0 ≤ ⟪total (h.rows Bool) E,total (h.rows Bool) F⟫ := by
  apply ge_of_tendsto' (image_inner _ _)
  intro i
  change 0 ≤ ⟪moment (μ i) (rowPower Bool x i) (mark E i),
    moment (μ i) (rowPower Bool x i) (mark F i)⟫
  simp only [moment,meanVec,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    rowPower,tensors,same,word_inner,prod_const,card_univ,Fintype.card_bool]
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro w _
  apply mul_nonneg ((μ i).nonneg _)
  apply mul_nonneg (mark_nn _ _ _)
  exact mul_nonneg ((μ i).nonneg _)
    (mul_nonneg (mark_nn _ _ _) (sq_nonneg _))

def variance (h : HasMoments μ x) (P : Level W) (a b : P.Label) :=
  ⟪P.value (h.rows Bool) a,P.value (h.rows Bool) b⟫

lemma variance_nonneg (h : HasMoments μ x) (P : Level W) (a b : P.Label) :
    0 ≤ variance h P a b := by
  rw [variance,Level.value,Level.value,average,average,
    real_inner_smul_left,real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (prob_nn _ _)) (mul_nonneg
    (inv_nonneg.mpr (prob_nn _ _)) (total_pair h _ _))

lemma variance_le (hu : Uniform (h.rows Bool) M) (P : Level W) (a b : P.Label) :
    variance h P a b ≤ M^2 := by
  rw [variance,pow_two]
  apply (real_inner_le_norm _ _).trans
  exact mul_le_mul (hu _) (hu _) (norm_nonneg _)
    ((norm_nonneg _).trans (hu (P.event a)))


end Wick

end Subthree.Frob
