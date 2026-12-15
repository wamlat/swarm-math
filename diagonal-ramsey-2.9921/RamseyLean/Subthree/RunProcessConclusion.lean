import Subthree.RunProcessConstruction
import Subthree.RunJointConclusion

/-! The marked process construction suffices for the asymptotic diagonal bound. -/
noncomputable section
namespace Subthree

theorem of_processes
    (h : ∀ {s : Setting} (P : Plan s), Listed P → ∀ (R : Run P) E F Z,
      R.ThreePieces E F Z → R.ProcessConstruction E F Z) :
    Conclusion := by
  apply of_joint_samples
  intro s P hp R E F Z hs
  exact hs.marked_sample (h P hp R E F Z hs)

end Subthree
