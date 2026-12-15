import Subthree.OneBlock

/-! Crossing of two layouts implies orthogonality of their products
in the limiting space, even when the underlying tensors coincide. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def repeatOn (e : A × C ≃ B) (z : Seq (Slots A I)) : Seq (Slots B I) :=
  Ultra.Seq.mk (H := Slots B I) (fun i => copies e (z.val i)) (by
    apply of_limit
    simp only [copies_norm]
    exact (image_norm z).pow _)

lemma repeat_norm (e : A × C ≃ B) (z : Seq (Slots A I)) :
    ‖image (repeatOn e z)‖ = ‖image z‖ ^ Fintype.card C := by
  apply tendsto_nhds_unique (image_norm _)
  exact ((image_norm z).pow _).congr' (Eventually.of_forall fun i => (copies_norm e (z.val i)).symm)

lemma repeat_split (e : A × C ≃ B) (c : C) (z : Seq (Slots A I)) :
    repeatOn e z = combine (isolate e c) z (repeatOn (Equiv.refl (A × Rest c)) z) := by
  apply Subtype.ext
  exact funext fun i => copies_split e c (z.val i)

theorem Primitive.repeated {z : Seq (Slots A I)} (hz : Primitive (image z))
    (e f : A × C ≃ B) (c d : C) (a b : A)
    (ha : (f.symm (e (a,c))).2 = d) (hb : (f.symm (e (b,c))).2 ≠ d) :
    ⟪image (repeatOn e z),image (repeatOn f z)⟫ = 0 := by
  rw [repeat_split e c]
  exact hz.crossing (isolate e c) (fun t => (f.symm t).2 = d)
    ⟨a,ha⟩ ⟨b,hb⟩ _ _ (fun i => copies_factors f d (z.val i))

end Tensor
end Subthree.Frob
