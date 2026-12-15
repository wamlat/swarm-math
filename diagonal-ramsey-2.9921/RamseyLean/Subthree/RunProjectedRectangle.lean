import Subthree.RunProjectedSign

/-! The projected square pairing has nonnegative limiting integral on every graph rectangle. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Tensor
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

theorem ThreePieces.projected_rectangle (h : R.ThreePieces E F Z) (j : Bool)
    (hk : R.AdmissibleEntry K) (A B : Event R.Row) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun i => (draws R.rowWeights i).mean
      (masked (box A B) (fun i w => R.readPiece F j i w * (K i w.1 w.2)^2) i)) U (𝓝 a) := by
  obtain ⟨a,ha,ht⟩ := h.projected_sign j (hk.mask A B)
  refine ⟨a,ha,ht.congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [draws]
  rw [← Wick.squared_mean,R.readPiece_eq]
  apply congrArg (Wick.squared _).mean
  funext w
  rw [masked,mark_box]
  by_cases hu : w.1 ∈ A i <;> by_cases hv : w.2 ∈ B i <;> simp [mark,hu,hv,flatten]

end Subthree.Run
