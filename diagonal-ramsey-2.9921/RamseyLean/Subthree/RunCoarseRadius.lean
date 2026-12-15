import Subthree.RunCoarseScale

/-! Use a common coefficient radius on all positive coarse labels and zero on a coarse label of limiting mass zero. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}

lemma parent_positive (h : H.Finer D) (a : H.Label)
    (hp : 0 < prob R.rowWeights (H.event a)) :
    0 < prob R.rowWeights (D.event (parent h a)) := by
  apply hp.trans_le
  apply le_of_tendsto_of_tendsto' (prob_lim _ _) (prob_lim _ _)
  intro i
  apply Weights.mean_mono
  intro w
  by_cases hw : w ∈ H.event a i
  · have hu : H.tag i w = a := hw
    have hv : w ∈ D.event (parent h a) i := by
      change D.tag i w = parent h a
      rw [← parent_tag h i w,hu]
    simp [mark,hw,hv]
  rw [mark,ite_eq_right hw]
  exact mark_nn _ _ _

def coeffRadius (D : Level R.Row) (a : D.Label) :=
  if 0 < prob R.rowWeights (D.event a) then 2/R.c else 0

lemma coeffRadius_bounds (D : Level R.Row) (a : D.Label) :
    coeffRadius D a ∈ Set.Icc (0:ℝ) (2/R.c) := by
  have hc := R.hc
  unfold coeffRadius
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨le_rfl,by positivity⟩

end Subthree.Run
