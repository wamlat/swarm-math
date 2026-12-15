import Subthree.SequenceSum

/-! The product of the two rounded lists is a finite linear
combination of genuine indicator counts, with no approximation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe Padded
namespace Lists
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (L i)]

variable (R : Lists W L n) (S : Lists V L n)

theorem average_counts (m : ℕ) :
    (R.average m).counts (S.average m) = allowance m • allowance m •
      ∑ a, ∑ b, (R.threshold m a).counts (S.threshold m b) := by
  apply Ultra.Seq.ext
  intro i
  simp only [Ultra.Seq.smul_val,Ultra.Seq.sum_val]
  change (R.average m).matrix i * ((S.average m).matrix i)ᵀ =
    allowance m • allowance m • ∑ a, ∑ b,
      (R.threshold m a).matrix i * ((S.threshold m b).matrix i)ᵀ
  rw [average_matrix,average_matrix,Matrix.transpose_smul,Matrix.transpose_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sum_mul]
  simp only [Matrix.mul_sum]

theorem average_projection (m : ℕ) :
    project n (image ((R.average m).counts (S.average m))) =
      allowance m • allowance m •
        ∑ a, ∑ b, project n (image ((R.threshold m a).counts (S.threshold m b))) := by
  simp only [average_counts,Ultra.image_smul,Ultra.image_sum,map_sum,map_smul]

end Lists
end Subthree.Frob
