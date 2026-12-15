import Subthree.JointData

/-! Split long blocks for kernel reduction. -/
namespace Subthree.Numeric

lemma appendJoints {s t : List Grid.Span} {w z : List Joint}
    (hw : checkJoints s w = true) (hz : checkJoints t z = true) :
    checkJoints (s ++ t) (w ++ z) = true := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil => exact hz
    | cons => simp [checkJoints] at hw
  | cons x xs ih =>
    cases w with
    | nil => simp [checkJoints] at hw
    | cons y ys =>
      simp only [checkJoints,Bool.and_eq_true] at hw
      exact Bool.and_eq_true_iff.mpr ⟨hw.1,ih hw.2⟩

lemma splitJoints (s : List Grid.Span) (z : List Joint) (i : ℕ)
    (h : checkJoints (s.take i) (z.take i) = true)
    (k : checkJoints (s.drop i) (z.drop i) = true) : checkJoints s z = true := by
  simpa only [List.take_append_drop] using appendJoints h k

end Subthree.Numeric
