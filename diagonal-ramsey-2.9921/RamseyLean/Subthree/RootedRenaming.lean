import Subthree.RunThreePrices

/-! Changing slot names preserves products and primitive tensors. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def renameVec {K : Type} (e : A ≃ B) (x : Vec (A → K)) : Vec (B → K) :=
  Tensor.vec fun t => x (t ∘ e) ()

lemma rename_inner {K : Type} [Fintype K] (e : A ≃ B) (x y : Vec (A → K)) :
    ⟪renameVec e x,renameVec e y⟫ = ⟪x,y⟫ := by
  rw [entries,entries]
  exact (e.symm.arrowCongr (Equiv.refl K)).sum_comp (fun t => x t () * y t ())

lemma rename_norm {K : Type} [Fintype K] (e : A ≃ B) (x : Vec (A → K)) :
    ‖renameVec e x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,rename_inner]

def rename (e : A ≃ B) (x : Seq (Slots A I)) : Seq (Slots B I) :=
  Ultra.Seq.mk (H := Slots B I) (fun i => renameVec e (x.val i)) (by
    apply of_limit
    simp only [rename_norm]
    exact image_norm x)

lemma rename_pair (e : A ≃ B) (x : Seq (Slots A I)) (y : Seq (Slots B I)) :
    ⟪image (rename e x),image y⟫ = ⟪image x,image (rename e.symm y)⟫ := by
  apply tendsto_nhds_unique (image_inner _ _)
  apply (image_inner x (rename e.symm y)).congr'
  filter_upwards with i
  change ⟪x.val i,renameVec e.symm (y.val i)⟫ = ⟪renameVec e (x.val i),y.val i⟫
  rw [← rename_inner e]
  have he : renameVec e (renameVec e.symm (y.val i)) = y.val i := by
    ext t u
    cases u
    simp [renameVec,Tensor.vec,Function.comp_def]
  rw [he]

end Subthree.Frob.Tensor.Rooted
