import Subthree.ComplementPiece

/-! The two orthogonality tests of Section 12. The first applies
to every pair of generators. The second extends to vectors passing
the one-sided transport test. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

namespace RowOp.Positive

variable {D : RowOp I n} {hp : D.Positive} {E : Projector I} {G : Set (Generator I J n)}

omit [∀ i, DecidableEq (I i)] in
lemma raw (D : RowOp I n) (X Y : Generator I J n) :
    ⟪image (X.pair Y),D.elem⟫ = ⟪X.elem,D.act J Y.elem⟫ := by
  rw [← D.pair,project_inner,project_ops D.bounded]

variable (h : (hp.piece E).elem = Generator.target G D)
include h

theorem complementary_test {X Y : Generator I J n} (hx : X ∈ G) (hy : Y ∈ G) :
    ⟪image (X.pair Y),D.elem-(hp.piece E).elem⟫ = 0 := by
  rw [← hp.complement_elem E,raw,← RowOp.pair]
  exact (Submodule.mem_orthogonal _ _).mp (hp.complement_orthogonal E h) _
    (Generator.pair_mem hx hy)

theorem extended_test {B : Multiplier I K} {N : Submodule ℝ (Space (Mats K J))}
    (hb : ∀ᶠ i in U, D.T i = B.T i * (B.T i)ᵀ)
    (t : B.Transport (Support.span G) N) (X Y : Generator I J n)
    (hy : (B.adj.left J).lift Y.elem ∈ N) :
    ⟪image (X.pair Y),D.elem-(hp.piece E).elem⟫ = 0 := by
  rw [← hp.complement_elem E,raw,RowOp.extend (hp.piece_pos E.complement)
    (hp.complement_orthogonal E h) (hp.complement_dom E hb) t hy,inner_zero_right]

end RowOp.Positive
end Subthree.Frob
