import Subthree.TensorBlocks

/-! A cut through just one primitive block suffices for orthogonality,
regardless of the other blocks in the product. -/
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

def assemble (e : A × C ≃ B) (z : C → Seq (Slots A I)) : Seq (Slots B I) :=
  Ultra.Seq.mk (H := Slots B I) (fun i => blocks e fun c => (z c).val i) (by
    apply of_limit
    simp only [blocks_norm]
    exact tendsto_finsetProd univ fun c _ => image_norm (z c))

lemma assembled_inner (e : A × C ≃ B) (z y : C → Seq (Slots A I)) :
    ⟪image (assemble e z),image (assemble e y)⟫ = ∏ c, ⟪image (z c),image (y c)⟫ := by
  apply tendsto_nhds_unique (image_inner _ _)
  exact (tendsto_finsetProd univ fun c _ => image_inner (z c) (y c)).congr'
    (Eventually.of_forall fun i =>
      (blocks_inner e (fun c => (z c).val i) (fun c => (y c).val i)).symm)

lemma assemble_split (e : A × C ≃ B) (z : C → Seq (Slots A I)) (c : C) :
    assemble e z = combine (isolate e c) (z c)
      (assemble (Equiv.refl (A × Rest c)) (fun d => z d.val)) := by
  apply Ultra.Seq.ext
  exact fun i => blocks_split e c (fun d => (z d).val i)

theorem assembled_crossing (e : A × C ≃ B) (z : C → Seq (Slots A I)) (c : C)
    (hz : Primitive (image (z c))) (p : B → Prop) [DecidablePred p]
    (hp : ∃ a, p (e (a,c))) (hn : ∃ a, ¬p (e (a,c)))
    (y : Seq (Slots B I)) (hy : ∀ i, Factors p (y.val i)) :
    ⟪image (assemble e z),image y⟫ = 0 := by
  rw [assemble_split e z c]
  exact hz.crossing (isolate e c) p hp hn _ y hy

end Tensor
end Subthree.Frob
