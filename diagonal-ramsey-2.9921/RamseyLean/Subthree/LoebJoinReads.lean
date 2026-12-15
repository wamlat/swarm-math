import Subthree.LoebJoinSides

/-! Both coordinate families remain observations on the same sample in the combined vector space. -/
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
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω]
  {Y : Point (Pair W) → Ω} {H : J → Ω → ℝ} {H' : K → Ω → ℝ}

omit [∀ i, Nonempty (W i)] in
lemma join_single_l (X Z : Side μ I J) (X' Z' : Side μ L K) (j : J) :
    single (joinSide X X') (joinSide Z Z') (.inl j) = single X Z j := by
  funext i w
  simp only [single,joinSide,joinVec,Sum.elim_inl,pair_inner,inner_zero_left,add_zero]

omit [∀ i, Nonempty (W i)] in
lemma join_single_r (X Z : Side μ I J) (X' Z' : Side μ L K) (k : K) :
    single (joinSide X X') (joinSide Z Z') (.inr k) = single X' Z' k := by
  funext i w
  simp only [single,joinSide,joinVec,Sum.elim_inr,pair_inner,inner_zero_left,zero_add]

theorem Reads.join (h : Reads X Z Y H) (h' : Reads X' Z' Y H') :
    Reads (joinSide X X') (joinSide Z Z') Y (Sum.elim H H') := by
  refine ⟨h.1,?_⟩
  rintro (j|k)
  · rw [join_single_l]; exact h.2 j
  rw [join_single_r]; exact h'.2 k

end Subthree.Frob.Loeb
