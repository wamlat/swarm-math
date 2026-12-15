import Subthree.RunLimitRepresented
import Subthree.FullRows

/-! Conditional 2.9921 implication. The remaining hypothesis is the graph construction HasLimit for every listed run. -/
noncomputable section
namespace Subthree

theorem of_limit_data (h : ∀ {s : Setting} (P : Plan s), Listed P → ∀ R : Run P, R.HasLimit) :
    Conclusion := by
  apply of_checked_rows (fun P hp R => Classical.choose (h P hp R).lift)
  · exact fun P hp R => (Classical.choose_spec (h P hp R).lift).1
  exact fun P hp R => (Classical.choose_spec (h P hp R).lift).2

end Subthree
