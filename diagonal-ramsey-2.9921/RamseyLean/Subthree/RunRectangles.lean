import Subthree.RunQuadratic

/-! An exact three-way split on the original finite row spaces and uniform rectangle bounds for its parts. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}


def KernelRect (D D' : RowOp R.Row R.pwr) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ u v : Finset (R.Row i),
    |∑ x ∈ u, ∑ y ∈ v, (R.rowWeights i).mass x * (R.rowWeights i).mass y *
      (R.kernel D i x y * R.kernel D' i x y)| ≤ ε

lemma kernel_rect {D D' : RowOp R.Row R.pwr} (h : RectSmall D.rep D'.rep) :
    KernelRect (R := R) D D' := by
  intro ε he
  filter_upwards [h ε he] with i hi u v
  apply le_trans _ (hi u v)
  apply le_of_eq
  congr 1
  rw [← R.kernel_encode D i,← R.kernel_encode D' i]
  unfold boxPair
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [encode,Matrix.of_apply]
  rw [mul_mul_mul_comm (√_ * √_),← sq,mul_pow,
    Real.sq_sqrt ((R.rowWeights i).nonneg _),Real.sq_sqrt ((R.rowWeights i).nonneg _)]

namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h

theorem kernel_total (j : Bool) (i : ℕ) (x y : R.Row i) :
    R.kernel (R.part E j) i x y + R.kernel (R.part F j) i x y +
    R.kernel (R.part Z j) i x y = (R.x i).X j x y := by
  have he : (R.part E j).rep.val i + (R.part F j).rep.val i + (R.part Z j).rep.val i =
      (R.overlap j).rep.val i := by
    change (R.pwr i:ℝ)⁻¹ • (R.part E j).T i + (R.pwr i:ℝ)⁻¹ • (R.part F j).T i +
      (R.pwr i:ℝ)⁻¹ • (R.part Z j).T i = (R.pwr i:ℝ)⁻¹ • (R.overlap j).T i
    rw [← smul_add,← smul_add,part,part,part,(h.2 j).split.pieces (R.overlap_positive j)]
  rw [← R.kernel_overlap j i,kernel,kernel,kernel,kernel,← he,decode_add,decode_add]

theorem rectangles (j k : Bool) :
    KernelRect (R := R) (R.part E j) (R.part F k) ∧
    KernelRect (R := R) (R.part E j) (R.part Z k) ∧
    KernelRect (R := R) (R.part F j) (R.part Z k) := by
  obtain ⟨a,b,c⟩ := (h.2 j).rectangles (h.2 k) R.list_quad_orthogonal
    Padded.restricts Quad.restricts
  exact ⟨kernel_rect a,kernel_rect b,kernel_rect c⟩

end ThreePieces

end Subthree.Run
