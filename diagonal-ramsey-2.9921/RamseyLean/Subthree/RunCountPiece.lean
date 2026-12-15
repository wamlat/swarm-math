import Subthree.CommonListProjection

/-! A simultaneous positive list part for the actual graph overlaps.
The complementary operators are positive on every finite row space. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def part (E : Projector R.Row) (j : Bool) := (R.overlap_positive j).piece E

structure CountPiece (E : Projector R.Row) : Prop where
  exact_projection : ∀ j, (R.part E j).elem = Generator.target R.listRows (R.overlap j)
  right : ∀ j, (R.part E j).elem = E.right R.Row (R.overlap j).elem
  left : ∀ j, (R.part E j).elem = E.left R.Row (R.overlap j).elem

theorem count_piece : ∃ E : Projector R.Row, R.CountPiece E := by
  obtain ⟨E,he⟩ := R.row_admissible.project_family R.overlap R.preserves_lists
  have ht := fun j => (R.overlap_positive j).common E (he j)
  refine ⟨E,fun j => (ht j).2.symm,fun j => (ht j).2.symm.trans (he j),?_⟩
  exact fun j => (ht j).2.symm.trans (ht j).1

theorem part_positive (E : Projector R.Row) (j : Bool) : (R.part E j).Positive :=
  (R.overlap_positive j).piece_pos E

theorem part_sum (E : Projector R.Row) (j : Bool) (i : ℕ) :
    (R.part E j).T i + (R.part E.complement j).T i =
      (R.pwr i:ℝ) • encode (R.rowWeights i) (R.rowWeights i) ((R.x i).X j) := by
  unfold part
  rw [RowOp.Positive.complement_matrix,add_sub_cancel,R.overlap_formula]

theorem joint_parts {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {G : Set (Generator R.Row J R.pwr)} (h : Generator.Admissible G)
    (ho : Generator.generated R.listRows ≤ (Generator.generated G)ᗮ)
    (hp : ∀ j, Generator.Preserves (R.overlap j) G) :
    ∃ E F Z : Projector R.Row, R.CountPiece E ∧
      ∀ j, Generator.Decomposition R.listRows G (R.overlap j) (R.overlap_positive j) E F Z := by
  obtain ⟨E,F,Z,hd⟩ := R.row_admissible.decompose h ho R.overlap R.overlap_positive
    R.preserves_lists hp
  exact ⟨E,F,Z,⟨fun j => (hd j).first,fun j => (hd j).first_right,fun j => (hd j).first_left⟩,hd⟩

end Subthree.Run
