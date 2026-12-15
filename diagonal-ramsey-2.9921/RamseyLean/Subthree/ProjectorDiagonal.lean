import Subthree.PairedApprox

/-! A diagonal choice works for the whole family, including the
two systems of projections at once. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Projector

def diagonal (E : ℕ → Projector I) (k : ℕ → ℕ) : Projector I where
  P i := (E (k i)).P i
  proj i := (E (k i)).proj i

def meets (E : Projector I) (D : RowOp I n) (x : Seq (Mats I I)) (m i : ℕ) :=
  dist (x.val i) (D.rep.val i * E.P i) ≤ 2 * allowance m

lemma often {E : Projector I} {D : RowOp I n} {x : Seq (Mats I I)} {m : ℕ}
    (h : ‖image x - E.right I D.elem‖ ≤ allowance m) :
    ∀ᶠ i in U, meets E D x m i := by
  have ht := image_dist x ((E.action.right I).sectionMap D.rep)
  have hl := (le_trans (dist_eq_norm _ _).le h).trans_lt
    (by simpa only [two_mul] using lt_add_of_pos_left (allowance m) (allowance_pos m) :
      allowance m < 2*allowance m)
  rw [RowOp.elem,right,Maps.lift_image] at hl
  exact ht.eventually (ge_mem_nhds hl)

lemma exact_action {E : ℕ → Projector I} {D : RowOp I n} {x : Seq (Mats I I)}
    {k : ℕ → ℕ} (hk : Tendsto k U atTop)
    (he : ∀ᶠ i in U, meets (E (k i)) D x (k i) i) :
    image x = (diagonal E k).right I D.elem := by
  have ht := (allowance_limit.comp hk).const_mul 2
  rw [mul_zero] at ht
  rw [RowOp.elem,right,Maps.lift_image,image_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) he

end Projector
end Subthree.Frob
