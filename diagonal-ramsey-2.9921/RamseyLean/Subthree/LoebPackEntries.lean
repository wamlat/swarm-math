import Subthree.RunRecipeOrthogonal

/-! Two rectangular entries can be added by disjoint placement of the active coordinates of both ends of each entry. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor _root_.Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
open Quad (SG Occupies place place_back place_disjoint place_op place_support)
variable [Fintype A] [Fintype B] [DecidableEq B]
  {ρ : Weights A} {x y u v : A → Vec B} {k l m n : ℕ} {a b c d : ℝ}

omit [Fintype A] [Fintype B] [DecidableEq B] in
lemma common_support (hx : Occupies x n k) (hy : Occupies y n l) :
    ∃ S : Finset B, S.card ≤ (k+l)*n ∧
      (∀ i j, j ∉ S → x i j () = 0) ∧ (∀ i j, j ∉ S → y i j () = 0) := by
  obtain ⟨S,hs,hS⟩ := hx
  obtain ⟨T,ht,hT⟩ := hy
  refine ⟨S ∪ T,?_,fun i j h => hS i j (fun hj => h (mem_union_left _ hj)),
    fun i j h => hT i j (fun hj => h (mem_union_right _ hj))⟩
  rw [add_mul]
  exact (card_union_le _ _).trans (add_le_add hs ht)

omit [Fintype A] in
lemma disjoint_entries {S T : Finset B} (f : ↥S ↪ B) (g : ↥T ↪ B)
    (hd : ∀ i j, g j ≠ f i) (hy : ∀ i j, j ∉ S → y i j () = 0)
    (hv : ∀ i j, j ∉ T → v i j () = 0) (i j : A) :
    ⟪place f * x i + place g * u i,place f * y j + place g * v j⟫ =
      ⟪x i,y j⟫ + ⟪u i,v j⟫ := by
  simp only [inner_add_left,inner_add_right,move_left,place_back f (y j) (hy j),
    place_back g (v j) (hv j),place_disjoint f g hd,
    place_disjoint g f (fun a b => (hd b a).symm),inner_zero_right,add_zero,zero_add]

end Subthree.Frob.Loeb
