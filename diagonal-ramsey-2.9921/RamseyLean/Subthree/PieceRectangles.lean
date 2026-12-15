import Subthree.RemainderOrthogonal

/-! Section 12. Uniform rectangular orthogonality across distinct
pieces for two possibly different operators in the same family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

namespace Generator
variable {G : Set (Generator I J n)} {H : Set (Generator I L n)}
  {E F R : Projector I} {D D' : RowOp I n} {hp : D.Positive} {hq : D'.Positive}

namespace Decomposition

theorem rectangles (d : Decomposition G H D hp E F R) (d' : Decomposition G H D' hq E F R)
    (ho : generated G ≤ (generated H)ᗮ) (hg : Restricts G) (hh : Restricts H) :
    RectSmall (hp.piece E).rep (hq.piece F).rep ∧
    RectSmall (hp.piece E).rep (hq.piece R).rep ∧
    RectSmall (hp.piece F).rep (hq.piece R).rep := by
  refine ⟨rect_small _ _ fun s t => ?_, rect_small _ _ fun s t => ?_,
    rect_small _ _ fun s t => ?_⟩
  · exact (Submodule.mem_orthogonal' _ _).mp
      (ho (hg.invariant s t d.first_mem)) _ d'.second_mem
  · exact d'.rest_first ho (hg.invariant s t d.first_mem)
  · exact d'.rest_second ho (hh.invariant s t d.second_mem)

end Decomposition
end Generator
end Subthree.Frob
