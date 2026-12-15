import Subthree.TensorCrossing

/-! A product over a split descends to the limiting Hilbert space.
A sequence orthogonal to all such products has small flattening. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

abbrev Cols (I : ℕ → Type) (i : ℕ) := Vec (I i)

def boxes (e : ∀ i, I i × J i ≃ K i) (x : Seq (Cols I)) (y : Seq (Cols J)) :
    Seq (Cols K) :=
  Ultra.Seq.mk (H := Cols K) (fun i => box (e i) (x.val i) (y.val i)) (by
    apply of_limit
    simp only [box_norm]
    exact (image_norm x).mul (image_norm y))

lemma boxes_norm (e : ∀ i, I i × J i ≃ K i) (x : Seq (Cols I)) (y : Seq (Cols J)) :
    ‖image (boxes e x y)‖ = ‖image x‖ * ‖image y‖ := by
  apply tendsto_nhds_unique (image_norm _)
  exact ((image_norm x).mul (image_norm y)).congr' <|
    Eventually.of_forall fun i => (box_norm (e i) (x.val i) (y.val i)).symm

lemma boxes_inner (e : ∀ i, I i × J i ≃ K i) (x a : Seq (Cols I)) (y b : Seq (Cols J)) :
    ⟪image (boxes e x y),image (boxes e a b)⟫ =
    ⟪image x,image a⟫ * ⟪image y,image b⟫ := by
  apply tendsto_nhds_unique (image_inner _ _)
  exact ((image_inner x a).mul (image_inner y b)).congr' <|
    Eventually.of_forall fun i => (box_inner (e i) (x.val i) (a.val i) (y.val i) (b.val i)).symm

def Weak (e : ∀ i, I i × J i ≃ K i) (z : Seq (Cols K)) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ i in U, Op (flat (e i) (z.val i)) c

theorem weak_of_orthogonal (e : ∀ i, I i × J i ≃ K i) (z : Seq (Cols K))
    (h : ∀ x y, ⟪image z,image (boxes e x y)⟫ = 0) : Weak e z := by
  intro c hc
  have hw (i : ℕ) : ∃ x : Vec (I i), ∃ y : Vec (J i), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      (⟪z.val i,box (e i) x y⟫ < c → Op (flat (e i) (z.val i)) c) := by
    by_cases ho : Op (flat (e i) (z.val i)) c
    · exact ⟨0,0,by simp,by simp,fun _ => ho⟩
    obtain ⟨x,y,hx,hy,ht⟩ := witness _ _ hc.le ho
    exact ⟨x,y,hx.le,hy.le,fun hl => (ht.not_ge hl.le).elim⟩
  choose x y hx hy ht using hw
  let X := Ultra.Seq.mk (H := Cols I) x (Controlled.of_bound (Eventually.of_forall hx))
  let Y := Ultra.Seq.mk (H := Cols J) y (Controlled.of_bound (Eventually.of_forall hy))
  have hu := image_inner z (boxes e X Y)
  rw [h] at hu
  exact (hu.eventually (gt_mem_nhds hc)).mono fun i hi => ht i hi

end Tensor
end Subthree.Frob
