import Subthree.RunDeletionReduction
import Subthree.RunJointConclusion

/-! Only the ordered deletion tests on graph samples are assumed in this conditional diagonal bound. -/
noncomputable section
namespace Subthree

theorem of_deletion_tests
    (h : ∀ {s : Setting} (P : Plan s), Listed P → ∀ (R : Run P) E F Z,
      R.ThreePieces E F Z → R.DeletionTests E Z) :
    Conclusion := by
  apply of_joint_samples
  intro s P hp R E F Z hs
  exact hs.complete_of_deletion (h P hp R E F Z hs)

end Subthree
