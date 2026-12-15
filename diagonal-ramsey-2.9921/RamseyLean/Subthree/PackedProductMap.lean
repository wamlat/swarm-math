import Subthree.ProductRepresentation

/-! Tensor the block maps in disjoint coordinates. Their operator bounds multiply. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

omit [Fintype A] in
lemma Represents.add_block {n : ℕ} (hr : Represents E R (covered R) n a)
    (hb : B ∉ R) (hd : Disjoint B (covered R))
    (hE : Op (E B) b) (ha : 0 ≤ a) (hp : 0 ≤ b) :
    Represents E (insert B R) (covered (insert B R)) (n+1) (b*a) := by
  obtain ⟨L,hL,he⟩ := hr
  let e := joinKeys hd (covered_insert B R).symm I
  refine ⟨nextMap e (E B) L,next_op e hE hL hp ha,?_⟩
  intro x z
  rw [prod_insert hb,← he]
  have hh := next_apply e (E B) L z (pick B x) (pick (covered R) x)
  rwa [show e (pick B x,pick (covered R) x) = pick (covered (insert B R)) x
    from join_pick hd (covered_insert B R).symm x] at hh

omit [Fintype A] in
lemma represents (h : Fits S R) (he : ∀ B ∈ R, Op (E B) (w B))
    (hw : ∀ B ∈ R, 0 ≤ w B) :
    Represents E R (covered R) R.card (∏ B ∈ R, w B) := by
  induction R using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty,prod_empty,show covered (∅ : Finset (Finset A)) = ∅ by simp [covered]]
    exact ⟨emptyMap A I K,empty_op _ _ _,fun x z => by rw [empty_apply,prod_empty]⟩
  | @insert B R hb ih =>
    have hr := ((fits_insert hb).mp h).2
    have hp : ∀ C ∈ R, 0 ≤ w C := fun C hc => hw C (mem_insert_of_mem hc)
    have hd := (subset_sdiff.mp hr.inside).2.symm
    have hu := ih hr (fun C hc => he C (mem_insert_of_mem hc)) hp
    rw [card_insert_of_notMem hb,prod_insert hb]
    exact hu.add_block hb hd (he B (mem_insert_self _ _)) (prod_nonneg hp)
      (hw B (mem_insert_self _ _))

lemma Move.represents (m : Move D i) (he : ∀ B ∈ cuts univ, Op (E B) (w B))
    (hw : ∀ B ∈ cuts univ, 0 ≤ w B) :
    Represents E m.blocks (covered m.blocks)ᶜᶜ m.blocks.card (∏ B ∈ m.blocks, w B) := by
  rw [compl_compl]
  exact Slots.represents m.fits (fun B hb => he B (m.proper hb)) (fun B hb => hw B (m.proper hb))

end Slots

end Subthree.Frob
