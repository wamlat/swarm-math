import Subthree.LoebDiagonalAtoms

/-! Orthogonal diagonalization preserves the centred sum of squares pointwise. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}
variable [DecidableEq J]

def squareSum (H : J → Ω → ℝ) (ω : Ω) := ∑ j, H j ω ^ 2

def centeredSquares (ν : Measure Ω) (H : J → Ω → ℝ) (ω : Ω) :=
  squareSum H ω - ∫ z, squareSum H z ∂ν

omit [MeasurableSpace Ω] in
lemma rotate_sum (H : J → Ω → ℝ) (hm : Orth M) :
    squareSum (rotated H M) = squareSum H := by
  funext ω
  have he := rotated_squared H M ω
  rw [hm.right,Matrix.one_mulVec] at he
  simpa only [dotProduct,squared,squareSum,sq] using he

omit [DecidableEq J] in
lemma centered_eq {d : J → ℝ} (h : DiagonalFamily ν H d) :
    centeredSquares ν H = centeredSum H d := by
  funext ω
  unfold centeredSquares squareSum centeredSum fluctuation
  rw [integral_finsetSum _ fun i _ => (h.lp i).integrable_sq,sum_sub_distrib]
  simp_rw [h.variance]

omit [Fintype J] in
lemma family_diag (h : Family ν H) {d : J → ℝ} (hd : gram ν H = Matrix.diagonal d) :
    DiagonalFamily ν H d := by
  refine ⟨h,fun i => ?_,fun i j hij => ?_⟩
  · simp_rw [sq]
    change gram ν H i i = d i
    rw [hd,Matrix.diagonal_apply_eq]
  change gram ν H i j = 0
  rw [hd,Matrix.diagonal_apply_ne _ hij]

omit [DecidableEq J] in
theorem Family.diagonalize (h : Family ν H) :
    ∃ (G : J → Ω → ℝ) (d : J → ℝ), DiagonalFamily ν G d ∧
      centeredSquares ν H = centeredSum G d := by
  classical
  obtain ⟨Q,d,hq,hd⟩ := eigenbasis _ h.gram_pos.isHermitian
  have hh := family_diag (h.rotated Q) ((gram_rotate h Q).trans hd)
  refine ⟨_,_,hh,?_⟩
  rw [← centered_eq hh]
  unfold centeredSquares
  rw [rotate_sum H hq]

end Subthree.Frob.Loeb
