import Subthree.RunJointReduction

/-! A change of names for slots acts isometrically on the limiting tensor spaces. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {u v : Space (Slots A I)} {u' v' : Space (Slots B I)} {e : A ≃ B}

def Renames (e : A ≃ B) (u : Space (Slots A I)) (v : Space (Slots B I)) :=
  ∀ y : Seq (Slots B I), ⟪v,image y⟫ = ⟪u,image (rename e.symm y)⟫

lemma Renames.rep (h : Renames e u u') {x : Seq (Slots A I)} (hx : image x = u) :
    image (rename e x) = u' := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨y,rfl⟩ := representative w
  rw [h y,rename_pair,hx]

lemma rename_isometry (e : A ≃ B) (x y : Seq (Slots A I)) :
    ⟪image (rename e x),image (rename e y)⟫ = ⟪image x,image y⟫ := by
  apply tendsto_nhds_unique (image_inner _ _)
  apply (image_inner x y).congr'
  exact Eventually.of_forall fun i => (rename_inner e (x.val i) (y.val i)).symm

theorem Renames.pair (h : Renames e u u') (g : Renames e v v') : ⟪u',v'⟫ = ⟪u,v⟫ := by
  obtain ⟨x,hx⟩ := representative u
  obtain ⟨y,hy⟩ := representative v
  rw [← h.rep hx,← g.rep hy,rename_isometry,hx,hy]

end Subthree.Frob.Tensor.Rooted
