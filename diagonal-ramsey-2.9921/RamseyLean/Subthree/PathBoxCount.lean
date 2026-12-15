import Subthree.PathPrefixBox

/-! Count ordered assignments with given prefix values, excluding any tuple with a coordinate outside the window. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def Paths.matching (D : Paths Ω) (r : ℕ) (a : Fin k → Mark s) (ω : Ω) :=
  (choices (range (D.data ω r).size) k).filter fun t => D.atRow ω ∘ t ∈ box a

lemma Paths.mem_matching (D : Paths Ω) (r : ℕ) (a : Fin k → Mark s) (ω : Ω)
    (t : Fin k → ℕ) :
    t ∈ D.matching r a ω ↔ (∀ j, t j < (D.data ω r).size) ∧ Function.Injective t ∧
      ∀ j, cut s (D.track (t j) ω) = a j := by
  rw [matching,mem_filter,mem_choices,mem_box,and_assoc]
  simp only [mem_range,Function.comp_apply,atRow]

lemma Paths.outside_count (D : Paths Ω) {h : r ≤ s} {a : Fin k → Mark s}
    (ha : ¬∀ j, inside h (a j)) (ω : Ω) : D.matching r a ω = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨hh,_,he⟩ := (D.mem_matching r a ω t).mp ht
  apply ha
  intro j
  rw [← he j,inside_iff,D.visible_iff]
  exact hh j

lemma Paths.joint_box (D : Paths Ω) (r : ℕ) (a : Fin k → Mark s) (P : Measure Ω) :
    (D.joint r Set.univ k P).map Prod.snd (box a) =
      ∫⁻ ω, ((D.matching r a ω).card:ℝ≥0∞) ∂P := by
  rw [Measure.map_apply measurable_snd (box_meas a),
    ← lintegral_indicator_one ((box_meas a).preimage (measurable_snd (α := Ω))),
    D.joint_integral r MeasurableSet.univ P (f := (Prod.snd ⁻¹' box a).indicator 1)
      (measurable_const.indicator ((box_meas a).preimage measurable_snd))]
  apply lintegral_congr
  intro ω
  rw [addUp,D.members_all,matching,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  simp only [Set.indicator,Set.mem_preimage,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Pi.one_apply]

end Subthree.Frob.Prefix
