import Subthree.MeckePrefix

/-! A marked configuration records the regular value, locally finite counts, and a distinguished tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

structure View (Ξ : Type) (k : ℕ) where
  reg : Ξ
  points : ℕ → Measure Space
  finite : ∀ r, IsFiniteMeasure (points r)
  compat : ∀ {r s}, r ≤ s → points r = (points s).restrict (visible r)
  tuple : Fin k → Space

abbrev Report (Ξ : Type) (k s : ℕ) := Ξ × Measure (Mark s) × (Fin k → Mark s)

def View.read (s : ℕ) (x : View Ξ k) : Report Ξ k s :=
  (x.reg,(x.points s).map (cut s),heads s x.tuple)

def shorten (h : r ≤ s) (z : Report Ξ k s) : Report Ξ k r :=
  (z.1,(z.2.1.restrict {b | inside h b}).map (truncate h),truncate h ∘ z.2.2)

lemma restrict_meas (hs : MeasurableSet S) :
    Measurable (fun m : Measure Space => m.restrict S) := by
  apply Measure.measurable_of_measurable_coe
  intro B hb
  simp only [Measure.restrict_apply hb]
  exact Measure.measurable_coe (hb.inter hs)

lemma shorten_meas (h : r ≤ s) : Measurable (shorten (Ξ := Ξ) (k := k) h) := by
  have hm : Measurable (fun m : Measure (Mark s) => m.restrict {b | inside h b}) := by
    apply Measure.measurable_of_measurable_coe
    intro B hb
    simp only [Measure.restrict_apply hb]
    exact Measure.measurable_coe MeasurableSet.of_discrete
  exact measurable_fst.prodMk
    (((Measure.measurable_map _ (measurable_of_countable _)).comp
      (hm.comp measurable_snd.fst)).prodMk
        ((measurable_of_countable (fun a : Fin k → Mark s => truncate h ∘ a)).comp measurable_snd.snd))

omit [MeasurableSpace Ξ] in
lemma View.shorten_read (h : r ≤ s) (x : View Ξ k) : shorten h (x.read s) = x.read r := by
  unfold shorten read
  simp only [Measure.restrict_map (cut_meas s) MeasurableSet.of_discrete,
    Measure.map_map (measurable_of_countable (truncate h)) (cut_meas s)]
  rw [x.compat h]
  rfl

end Subthree.Frob.Prefix
