import Subthree.PathUniqueness

/-! Intersect a cylinder with a prefix window and count its occurrences using the ordered record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]

def inside (h : r ≤ s) (a : Mark s) := truncate h a ≠ 0

lemma inside_iff (h : r ≤ s) (y : Space) : inside h (cut s y) ↔ y ∈ visible r := Iff.rfl

lemma inside_nonzero {h : r ≤ s} {a : Mark s} (ha : inside h a) : a ≠ 0 := by
  rintro rfl
  exact ha rfl

lemma outside_disjoint {h : r ≤ s} {a : Mark s} (ha : ¬inside h a) :
    cylinder a ∩ visible r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨hy,hv⟩
  apply ha
  rw [← (show cut s y = a from hy)]
  exact (inside_iff h y).mpr hv

lemma inside_subset {h : r ≤ s} {a : Mark s} (ha : inside h a) :
    cylinder a ⊆ visible r := by
  intro y hy
  apply (inside_iff h y).mp
  rwa [show cut s y = a from hy]

lemma Paths.members_all (D : Paths Ω) (r : ℕ) (ω : Ω) :
    D.members r Set.univ ω = range (D.data ω r).size := by
  ext k
  rw [D.mem_members,Set.inter_univ,D.visible_iff,mem_range]

lemma Paths.restrict_cylinder (D : Paths Ω) (P : Measure Ω) {h : r ≤ s} {a : Mark s}
    (ha : inside h a) :
    (D.intensity P).restrict (visible r) (cylinder a) =
      ∫⁻ ω, (counts D.data s a ω:ℝ≥0∞) ∂P := by
  rw [Measure.restrict_apply (cylinder_meas _),Set.inter_eq_self_of_subset_left
    (inside_subset ha),D.cylinder_mass P (inside_nonzero ha)]

end Subthree.Frob.Prefix
