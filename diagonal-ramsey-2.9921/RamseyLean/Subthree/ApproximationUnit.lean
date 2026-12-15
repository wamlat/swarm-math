import Subthree.ApproximationCore

/-! The two mark events for an unmarked test. An empty list of rectangles represents the empty event. -/
noncomputable section
namespace Subthree
open Real Filter Finset Ultra Ramsey
open scoped Topology

namespace Approximation
variable {g : ℕ → Frame} {m : Ramsey.Mode} {M D a b z : ℝ} {i n : ℕ}

open MeasureTheory
open scoped ENNReal
variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
  {C : Codes X} {H : Codes Y} {ρ : Measure X} {P : X → Measure Ω}
  {χ : Ω → Bool} {t : Trial Ω Y} {κ : X → Measure (Ω × Y)}
  {L : Filter ℕ} {φ : ℕ → ℕ}

lemma unit_event (B : Set Unit) : B = ∅ ∨ B = Set.univ := by
  by_cases h : () ∈ B
  · exact Or.inr (Set.eq_univ_of_forall (fun _ => h))
  exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun _ => h))

def unitCodes : Codes Unit where
  sets := Set.univ
  ring := ⟨Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _⟩
  all := Set.mem_univ _
  count := Set.to_countable _
  generates := by
    refine MeasurableSpace.ext (fun A => ⟨fun _ =>
      MeasurableSpace.measurableSet_generateFrom (Set.mem_univ _),fun _ => ?_⟩)
    rcases unit_event A with rfl | rfl
    · exact MeasurableSet.empty
    exact MeasurableSet.univ

def emptyBatch (G : Frame) : Batch G := ⟨0,fun i => Fin.elim0 i⟩

lemma empty_along (g : ℕ → Frame) (m : Ramsey.Mode) (M D : ℝ) (L : Filter ℕ) :
    Along g m M D 0 0 0 L := by
  intro n
  filter_upwards with i
  have ht (f : Ramsey.Box (g i) → ℝ) : (emptyBatch (g i)).total f = 0 :=
    Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
  refine ⟨⟨emptyBatch (g i),0,0,fun j => Fin.elim0 j,?_,?_,?_,?_,?_⟩⟩ <;>
    simp [ht,(Ultra.allowance_pos n).le]

lemma trivial_prob (p : Measure Ω) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (trivialLift p) :=
  (Measure.isProbabilityMeasure_map_iff (μ := p) (f := fun ω => (ω,()))
    (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance


end Approximation

end Subthree
