import Subthree.RunJointReduction
import Subthree.RunLimitConclusion

/-! The remaining graph assertions for the conditional diagonal bound on the common sample space. -/
noncomputable section
namespace Subthree

theorem of_joint_samples
    (h : ∀ {s : Setting} (P : Plan s), Listed P → ∀ (R : Run P) E F Z,
      R.ThreePieces E F Z → ∃ (d : Run.JointSample R) (l : Run.Marks d), l.Complete E Z) :
    Conclusion := by
  apply of_limit_data
  intro s P hp R
  exact R.hasLimit_of_marks (h P hp R)

end Subthree
