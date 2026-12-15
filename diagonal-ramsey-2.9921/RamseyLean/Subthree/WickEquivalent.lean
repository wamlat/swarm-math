import Subthree.WickCovariance

/-! Changing representatives does not change a pairing. The normalized cell moment has a bounded row mask. -/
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

lemma same_image (e : Bool × D ≃ A) (he : Ultra.image v = Ultra.image z) :
    Ultra.image (repeatOn e v) = Ultra.image (repeatOn e z) := by
  have hv := repeated_bound (le_refl ‖Ultra.image v‖) (congrArg norm he.symm).le _ rfl e
  rw [he,sub_self,norm_zero,mul_zero] at hv
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)

def normalized (μ : ∀ i, Weights (W i)) (E : Event W) : Mask W where
  f i w := (prob μ E)⁻¹ * mark E i w
  bound := ⟨|(prob μ E)⁻¹|,Eventually.of_forall fun i w => by
    rw [abs_mul,abs_of_nonneg (mark_nn _ i w)]
    exact mul_le_of_le_one_right (abs_nonneg _) (mark_le _ _ _)⟩

lemma normalized_image (h : HasMoments μ x) (E : Event W) :
    Ultra.image (cellSeq h E) = Ultra.image (h.weighted (normalized μ E)) := by
  rw [cellSeq_image,average,total,← Ultra.image_smul]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change (prob μ E)⁻¹ • moment (μ i) (x i) (mark E i) =
    moment (μ i) (x i) (fun w => (prob μ E)⁻¹ * mark E i w)
  simp only [moment,meanVec,Finset.smul_sum,mul_smul,smul_comm (prob μ E)⁻¹]


end Wick

end Subthree.Frob
