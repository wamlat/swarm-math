import Subthree.LoebRectangleOrder

/-! Uniform second moments for a Gram entry times the square of another entry with a different ambient dimension. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {I : ℕ → Type} [∀ i, Fintype (I i)] {N : ℕ → ℕ}
open Ent.Normal (pairVec pair_inner)
variable {L : ℕ → Type} [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ L K} {b : ℝ}

lemma triple_square (X Z : Side μ I J) (X' Z' : Side μ L K) (j : J) (k : K) :
    Square (draws μ) (fun i w => single X Z j i w * (single X' Z' k i w)^2) := by
  let s : Unit ⊕ Bool → J ⊕ K := Sum.elim (fun _ => .inl j) (fun _ => .inr k)
  let U := joinSide X X'
  let V := joinSide Z Z'
  have he : entries (U.take s) (V.take s) =
      fun i w => single X Z j i w * (single X' Z' k i w)^2 := by
    funext i w
    change (∏ a, single U V (s a) i w) = _
    simp [Fintype.prod_sum_type,s,U,V,join_single_l,join_single_r,sq]
  rw [← he]
  exact entries_square _ _

lemma Square.congr {f g : ∀ i, W i → ℝ} (hf : Square μ f) (he : ∀ᶠ i in U, f i = g i) :
    Square μ g := by
  obtain ⟨C,hc⟩ := hf
  refine ⟨C,?_⟩
  filter_upwards [hc,he] with i hi hh
  rw [← hh]
  exact hi

end Subthree.Frob.Loeb
