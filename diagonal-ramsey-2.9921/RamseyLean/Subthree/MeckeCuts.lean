import Subthree.MeckeEvents

/-! A configuration reveals the whole distinguished tuple and the counts of arbitrary prefix events. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma View.reg_meas : Measurable (reg (Ξ := Ξ) (k := k)) := (read_meas 0).fst

lemma View.tuple_meas : Measurable (tuple (Ξ := Ξ) (k := k)) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro s
  exact (measurable_pi_apply (Fin.last s)).comp
    ((measurable_pi_apply j).comp (read_meas s).snd.snd)

def cutEvents (r : ℕ) : Set (Set Space) :=
  {S | ∃ s, r ≤ s ∧ ∃ B, S = cut s ⁻¹' B}

lemma cuts_inter (r : ℕ) : IsPiSystem (cutEvents r) := by
  rintro _ ⟨s,hs,A,rfl⟩ _ ⟨t,ht,B,rfl⟩ _
  exact ⟨max s t,hs.trans (le_max_left _ _),truncate (le_max_left s t) ⁻¹' A ∩
    truncate (le_max_right s t) ⁻¹' B,rfl⟩

lemma cuts_generate (r : ℕ) :
    (inferInstance : MeasurableSpace Space) = MeasurableSpace.generateFrom (cutEvents r) := by
  apply le_antisymm
  · apply MeasurableSpace.pi_eq_generateFrom_projections.le.trans
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨s,B,_,rfl⟩
    exact ⟨max r s,le_max_left _ _,
      {b | b ⟨s,Nat.lt_succ_of_le (le_max_right _ _)⟩ ∈ B},rfl⟩
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,_,B,rfl⟩
  exact cut_meas s MeasurableSet.of_discrete

lemma View.cut_eval (h : r ≤ s) (B : Set (Mark s)) :
    Measurable (fun x : View Ξ k => x.points r (cut s ⁻¹' B)) := by
  have he (x : View Ξ k) :
      x.points r (cut s ⁻¹' B) = (x.read s).2.1 (B ∩ {b | inside h b}) := by
    rw [x.compat h,Measure.restrict_apply (cut_meas s MeasurableSet.of_discrete),read]
    exact (Measure.map_apply (μ := x.points s) (s := B ∩ {b | inside h b})
      (cut_meas s) MeasurableSet.of_discrete).symm
  simp_rw [he]
  exact (Measure.measurable_coe MeasurableSet.of_discrete).comp (read_meas s).snd.fst

end Subthree.Frob.Prefix
