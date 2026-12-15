import Subthree.PositiveSum

/-! A single three-way decomposition of a family of positive row
operators. The first two pieces are the two orthogonal projections
in the limiting space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

variable [∀ i, DecidableEq (L i)]
namespace Generator
variable {G : Set (Generator I J n)} {H : Set (Generator I L n)}
  {B : Type} [Fintype B]

structure Decomposition (G : Set (Generator I J n)) (H : Set (Generator I L n))
    (D : RowOp I n) (hd : D.Positive) (E F R : Projector I) : Prop where
  split : IsSplit E F R
  first : (hd.piece E).elem = target G D
  second : (hd.piece F).elem = target H D
  first_right : (hd.piece E).elem = E.right I D.elem
  first_left : (hd.piece E).elem = E.left I D.elem
  second_right : (hd.piece F).elem = F.right I D.elem
  second_left : (hd.piece F).elem = F.left I D.elem
  rest : (hd.piece R).elem = R.right I D.elem

theorem Admissible.decompose (hg : Admissible G) (hh : Admissible H)
    (ho : generated G ≤ (generated H)ᗮ) (D : B → RowOp I n) (hp : ∀ j, (D j).Positive)
    (hd : ∀ j, Preserves (D j) G) (hd' : ∀ j, Preserves (D j) H) :
    ∃ E F R : Projector I, ∀ j, Decomposition G H (D j) (hp j) E F R := by
  obtain ⟨E,F,h,hq⟩ := hg.simultaneous hh ho D hd hd'
  obtain ⟨R,hr⟩ := IsSplit.extend h
  refine ⟨E,F,R,fun j => ?_⟩
  obtain ⟨he,hf⟩ := hq j
  obtain ⟨ha,hb⟩ := (hp j).common E he
  obtain ⟨hc,hu⟩ := (hp j).common F hf
  exact ⟨hr,hb.symm,hu.symm,hb.symm.trans he,hb.symm.trans ha,
    hu.symm.trans hf,hu.symm.trans hc,hr.remainder (hp j) (hb.symm.trans he) (hu.symm.trans hf)⟩

end Generator
end Subthree.Frob
