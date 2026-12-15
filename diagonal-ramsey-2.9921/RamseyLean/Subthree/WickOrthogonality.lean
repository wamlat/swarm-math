import Subthree.WickTensor

/-! Distinct partner maps force a cut through one primitive factor. Equal partner maps give the same repeated symmetric tensor. -/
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

lemma same_repeat (e : Bool × D ≃ A) (g : Bool × B ≃ A) (he : mate e = mate g)
    (hv : ∀ i, Symmetric (v.val i)) : repeatOn e v = repeatOn g v := by
  apply Ultra.Seq.ext
  intro i
  exact (hv i).same e g he

lemma repeat_inner (e : Bool × D ≃ A) (z : D → Seq (Slots Bool I)) (v : Seq (Slots Bool I)) :
    ⟪Ultra.image (assemble e z),Ultra.image (repeatOn e v)⟫ =
      ∏ d, ⟪Ultra.image (z d),Ultra.image v⟫ :=
  assembled_inner e z (fun _ => v)

lemma cross (e : Bool × D ≃ A) (g : Bool × B ≃ A) (he : mate e ≠ mate g)
    (u : D → Seq (Slots Bool I)) (hu : ∀ d, Primitive (Ultra.image (u d)))
    (v : Seq (Slots Bool I)) :
    ⟪Ultra.image (assemble e u),Ultra.image (repeatOn g v)⟫ = 0 := by
  obtain ⟨d,hd⟩ := different e g he
  exact assembled_crossing e u d (hu d)
    (fun a => (g.symm a).2 = (g.symm (e (false,d))).2) ⟨false,rfl⟩ ⟨true,hd⟩
    (repeatOn g v) (fun i => copies_factors g _ (v.val i))

theorem contraction (e : Bool × D ≃ A) (u : D → Seq (Slots Bool I))
    (hu : ∀ d, Primitive (Ultra.image (u d))) (hv : ∀ i, Symmetric (v.val i)) :
    ⟪Ultra.image (assemble e u),Ultra.image (sumPairs A v)⟫ =
      ∏ d, ⟪Ultra.image (u d),Ultra.image v⟫ := by
  rw [sumPairs_image,inner_sum,sum_eq_single (matching e)]
  · rw [same_repeat (enumeration (matching e)) e (matching_spec e) hv]
    exact repeat_inner _ _ _
  · intro m _ hm
    apply cross e (enumeration m) _ u hu v
    intro he
    exact hm (Subtype.ext ((enumeration_mate m).symm.trans he.symm))
  simp


end Wick

end Subthree.Frob
