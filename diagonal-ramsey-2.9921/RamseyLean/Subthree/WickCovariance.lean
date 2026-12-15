import Subthree.WickOrthogonality

/-! Use the genuine conditional covariance on every label of positive limiting mass, and zero on the remaining labels. -/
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

def cellSeq (h : HasMoments μ x) (E : Event W) : Seq (Cols I) :=
  if hp : 0 < prob μ E then
    Ultra.Seq.mk (H := Cols I) (fun i => meanVec (condition μ E i) (x i))
      (of_limit (average_lim h hp))
  else 0

lemma cellSeq_value (h : HasMoments μ x) (E : Event W) (i : ℕ) :
    (cellSeq h E).val i =
      if 0 < prob μ E then meanVec (condition μ E i) (x i) else 0 := by
  by_cases hp : 0 < prob μ E
  · rw [cellSeq,dite_eq_left hp,ite_eq_left hp]
    rfl
  rw [cellSeq,dite_eq_right hp,ite_eq_right hp]
  rfl

lemma cellSeq_image (h : HasMoments μ x) (E : Event W) :
    Ultra.image (cellSeq h E) = average h E := by
  rcases (prob_nn μ E).eq_or_lt with he|he
  · rw [cellSeq,dite_eq_right (not_lt.mpr he.ge),average,← he,_root_.inv_zero,zero_smul]
    exact map_zero (quotient _)
  apply ext_inner_left ℝ
  intro v
  obtain ⟨z,rfl⟩ := representative v
  apply tendsto_nhds_unique (image_inner _ _)
  apply (condition_test h he z).congr'
  apply Eventually.of_forall
  intro i
  simp only [cellSeq_value,ite_eq_left he,mean_test]

abbrev cov (h : HasMoments μ x) := cellSeq (h.rows Bool)

lemma cov_symmetric (h : HasMoments μ x) (E : Event W) (i : ℕ) :
    Symmetric ((cov h E).val i) := by
  rw [cov,cellSeq_value]
  split
  · change Symmetric (meanVec (condition μ E i) (fun w => word fun _ : Bool => x i w))
    simpa only [moment,one_smul] using
      symmetric_moment (condition μ E i) (x i) (fun _ => 1)
  intro t
  rfl


end Wick

end Subthree.Frob
