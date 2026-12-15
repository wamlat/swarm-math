import Subthree.KernelSpan

/-! Quadratic approximation in the retained graph law, with mean-square error measured before passing to the limit. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}


theorem ThreePieces.approximate (h : R.ThreePieces E F Z) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ K ∈ Submodule.span ℝ (Quad.tests R.rowWeights R.quadIndex R.pwr),
      ∀ᶠ i in U, (R.rowWeights i).avg (fun w v =>
        (R.kernel (R.part F j) i w v - K i w v)^2) < ε := by
  have hm : image (R.part F j).rep ∈ Generator.generated R.quadRows := (h.2 j).second_mem
  obtain ⟨K,hK,h⟩ := Quad.approximation R.pwr_limit hm he
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with i hi
  rw [← R.kernel_encode (R.part F j) i,← encode_sub,encode_norm] at hi
  rw [Weights.avg_rows]
  exact hi

end Subthree.Run
