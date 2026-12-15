import Subthree.LikelihoodMatchingBijection

/-! For identity covariance the pairing tensor tests equality of coordinates at paired slots. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq I] (t : A → I)

omit [Fintype I] [DecidableEq I] in
lemma compatible_iff (m : Matching A) : Compatible t m ↔
    ∀ i, t (enumeration m (true,i)) = t (enumeration m (false,i)) := by
  rw [Compatible,← enumeration_mate m]
  constructor
  · intro h i
    simpa only [partner,Bool.not_false] using h (enumeration m (false,i))
  intro h a
  obtain ⟨⟨b,i⟩,rfl⟩ := (enumeration m).surjective a
  rw [partner]
  cases b
  · exact h i
  exact (h i).symm

omit [Fintype I] in
lemma compatibility_test (m : Matching A) :
    Tensor.copies (enumeration m) (pairTensor (1 : Matrix I I ℝ)) t () =
      if Compatible t m then 1 else 0 := by
  simp only [Tensor.copies,pairTensor,Tensor.vec,Matrix.of_apply,Matrix.one_apply]
  split
  · next h =>
    exact prod_eq_one fun i _ => ite_eq_left ((compatible_iff t m).mp h i)
  next h =>
    rw [compatible_iff] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end Subthree.Frob.Residual.Retain
