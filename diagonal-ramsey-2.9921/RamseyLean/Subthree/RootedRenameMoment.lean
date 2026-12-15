import Subthree.RootedRenameProjection

/-! Relabelling slots transports the tensor-valued moments of a row event. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {u v : Space (Slots A I)} {u' v' : Space (Slots B I)} {e : A ≃ B}
open Cells
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {L : Type} {s : A → L} {t : B → L} (X Y : Side μ I L)

omit [DecidableEq A] [DecidableEq B] in
lemma rename_word {K : Type} (e : A ≃ B) (x : A → Vec K) (y : B → Vec K)
    (h : ∀ a, y (e a) = x a) :
    renameVec e (word x) = word y := by
  ext f u
  cases u
  change (∏ a, x a (f (e a)) ()) = ∏ b, y b (f b) ()
  exact Fintype.prod_equiv e _ _ fun a => by rw [h]

omit [DecidableEq A] [DecidableEq B] in
lemma rename_row (h : ∀ a, t (e a) = s a) (i : ℕ) (w : W i) :
    renameVec e.symm (tensors (X.take t).X i w) = tensors (X.take s).X i w := by
  apply rename_word
  intro b
  simp [Side.take,← h]

theorem rename_mass (h : ∀ a, t (e a) = s a) (T : Event W) :
    Renames e ((X.take s).mass T) ((X.take t).mass T) := by
  intro y
  rw [real_inner_comm,real_inner_comm (image (rename e.symm y))]
  apply tendsto_nhds_unique ((X.take t).full.test y (Cells.indicator T))
  apply ((X.take s).full.test (rename e.symm y) (Cells.indicator T)).congr'
  filter_upwards with i
  apply congrArg (μ i).mean
  funext w
  change _ * ⟪renameVec e.symm (y.val i),_⟫ = _ * ⟪y.val i,_⟫
  rw [← rename_row X h,rename_inner]

end Subthree.Frob.Tensor.Rooted
