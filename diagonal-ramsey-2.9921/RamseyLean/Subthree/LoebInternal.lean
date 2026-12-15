import Subthree.RootedJointTests
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.CondDistrib

/-! An internal event tests membership along the fixed ultrafilter on the graph indices. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

structure Point (W : ℕ → Type) where
  val : ∀ i, W i

def lift (E : Event W) : Set (Point W) :=
  {x | ∀ᶠ i in U, x.val i ∈ E i}

lemma mem (x : Point W) (E : Event W) :
    x ∈ lift E ↔ ∀ᶠ i in U, x.val i ∈ E i := Iff.rfl

lemma lift_empty : lift (fun _ => ∅ : Event W) = ∅ := by
  ext x
  simp [mem,(inferInstance : NeBot U).ne]

lemma lift_all : lift (fun _ => Set.univ : Event W) = Set.univ := by
  ext x
  simp [mem]

lemma lift_union (E F : Event W) : lift (fun i => E i ∪ F i) = lift E ∪ lift F := by
  ext x
  exact Ultrafilter.eventually_or

lemma lift_diff (E F : Event W) : lift (fun i => E i \ F i) = lift E \ lift F := by
  ext x
  simp only [Set.mem_sdiff,mem,eventually_and,Ultrafilter.eventually_not]

lemma lift_inter (E F : Event W) : lift (fun i => E i ∩ F i) = lift E ∩ lift F := by
  ext x
  exact eventually_and

end Subthree.Frob.Loeb
