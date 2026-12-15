import Subthree.BinaryTrace

/-! Finite sums of representatives and their values. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

def Seq.evalAt (i : ℕ) : Seq H →ₗ[ℝ] H i where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Seq.sum_val {B : Type} [Fintype B] (f : B → Seq H) (i : ℕ) :
    (∑ j, f j).val i = ∑ j, (f j).val i := map_sum (evalAt i) f univ

lemma image_sum {B : Type} [Fintype B] (f : B → Seq H) :
    image (∑ j, f j) = ∑ j, image (f j) := map_sum (quotient H) f univ

lemma image_smul (c : ℝ) (x : Seq H) : image (c • x) = c • image x :=
  map_smul (quotient H) _ _

end Subthree.Ultra
