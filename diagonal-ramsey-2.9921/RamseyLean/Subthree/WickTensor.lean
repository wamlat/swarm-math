import Subthree.WickRepeatBound

/-! The Wick tensor is the sum over all perfect pairings. Every term is a product of the same symmetric two-slot tensor. -/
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

def gaussian (A : Type) [Fintype A] [DecidableEq A] (v : Vec (Bool → J)) : Vec (A → J) :=
  ∑ m : Matching A, Tensor.copies (enumeration m) v

def sumPairs (A : Type) [Fintype A] [DecidableEq A] (v : Seq (Slots Bool I)) : Seq (Slots A I) :=
  ∑ m : Matching A, repeatOn (enumeration m) v

lemma sumPairs_val (A : Type) [Fintype A] [DecidableEq A] (v : Seq (Slots Bool I)) (i : ℕ) :
    (sumPairs A v).val i = gaussian A (v.val i) := by
  rw [sumPairs,Seq.sum_val]
  rfl

lemma sumPairs_image (A : Type) [Fintype A] [DecidableEq A] (v : Seq (Slots Bool I)) :
    Ultra.image (sumPairs A v) =
      ∑ m : Matching A, Ultra.image (repeatOn (enumeration m) v) :=
  Ultra.image_sum _

lemma odd_zero (ho : Odd (Fintype.card A)) (v : Seq (Slots Bool I)) : sumPairs A v = 0 := by
  have := empty_odd ho
  simp [sumPairs]

lemma sum_bound (A : Type) [Fintype A] [DecidableEq A] (hv : ‖Ultra.image v‖ ≤ M)
    (hz : ‖Ultra.image z‖ ≤ M) :
    ‖Ultra.image (sumPairs A v) - Ultra.image (sumPairs A z)‖ ≤
      (Fintype.card (Matching A) * lip M (Fintype.card (Idx A))) *
        ‖Ultra.image v - Ultra.image z‖ := by
  rw [sumPairs_image,sumPairs_image,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) fun m _ =>
    repeated_bound hv hz _ rfl (enumeration (A := A) m)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]


end Wick

end Subthree.Frob
