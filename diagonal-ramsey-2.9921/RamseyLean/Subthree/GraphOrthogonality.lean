import Subthree.UniformLists

/-! The two complement tests and both remainder tests of the graph decomposition hold uniformly over every fixed set of array constants. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

theorem list_orthogonal {D : RowOp R.Row R.pwr}
    (ho : D.elem ∈ (Generator.generated R.listRows)ᗮ) : R.NoCounts D := by
  apply R.no_counts D
  intro I _ _ A B ha hb
  obtain ⟨X,hx,Y,hy,he⟩ := Padded.all_counts (Padded.cubic R.pwr_limit) ha hb
  have hz := (Submodule.mem_orthogonal _ _).mp ho _ (Generator.pair_mem hx hy)
  rw [project_inner,project_ops D.bounded,he] at hz
  have ht := image_inner (A.counts B) D.rep
  rw [← RowOp.elem,hz] at ht
  apply ht.congr'
  filter_upwards with i
  rw [countTest,Lists.count_value,ha,hb,← R.kernel_encode D i,encode_inner,Weights.avg_rows]

namespace ThreePieces
variable {R} {E F Z : Projector R.Row} (h : R.ThreePieces E F Z)
include h

theorem orthogonal (j : Bool) :
    R.NoCounts (R.part E.complement j) ∧ R.NoSquares (R.part F.complement j) :=
  ⟨R.list_orthogonal (h.1.orthogonal j),R.part_no_squares _ j
    ((R.overlap_positive j).complement_orthogonal F (h.2 j).second)⟩

theorem remainder (j : Bool) :
    R.NoCounts (R.part Z j) ∧ R.NoSquares (R.part Z j) := by
  refine ⟨R.list_orthogonal ?_,R.part_no_squares _ j ?_⟩
  · exact (Submodule.mem_orthogonal _ _).mpr fun _ hx =>
      (h.2 j).rest_first R.list_quad_orthogonal hx
  exact (Submodule.mem_orthogonal _ _).mpr fun _ hx =>
    (h.2 j).rest_second R.list_quad_orthogonal hx

end ThreePieces

end Subthree.Run
