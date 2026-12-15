import Subthree.PathSample

/-! An infinite mark at each position is determined by the last coordinates of the successive records. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

abbrev Space := ℕ → ℕ

def cut (r : ℕ) (y : Space) : Mark r := fun j => y j.val

def visible (r : ℕ) : Set Space := {y | cut r y ≠ 0}

lemma cut_meas (r : ℕ) : Measurable (cut r) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

lemma cut_truncate (h : r ≤ s) (y : Space) : truncate h (cut s y) = cut r y := rfl

lemma visible_meas (r : ℕ) : MeasurableSet (visible r) :=
  (cut_meas r) (measurableSet_singleton (0 : Mark r)).compl

lemma visible_mono : Monotone visible := by
  intro r s h y he hz
  apply he
  rw [← cut_truncate h,hz]
  rfl

lemma visible_union : ⋃ r, visible r = ({0} : Set Space)ᶜ := by
  ext y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨r,hr⟩ (hz : y = 0)
    exact hr (by rw [hz]; rfl)
  contrapose!
  intro h
  apply not_not.mpr
  apply Set.mem_singleton_iff.mpr
  ext r
  have ht : cut r y = 0 := of_not_not (h r)
  exact congrFun ht (Fin.last r)

def Paths.track (D : Paths Ω) (k : ℕ) (ω : Ω) : Space :=
  fun j => (D.data ω j).entry k (Fin.last j)

lemma Paths.track_meas (D : Paths Ω) (k : ℕ) : Measurable (D.track k) :=
  Measurable.of_eval fun j =>
    (measurable_of_countable (fun T : Snapshot j => T.entry k (Fin.last j))).comp
      ((measurable_pi_apply j).comp D.meas)

lemma Paths.cut_track (D : Paths Ω) (r k : ℕ) (ω : Ω) :
    cut r (D.track k ω) = (D.data ω r).entry k := by
  ext j
  have hj := (D.valid ω).2 j.val r (Nat.le_of_lt_succ j.isLt)
  exact (congrFun (hj.2 k) (Fin.last j.val)).symm

end Subthree.Frob.Prefix
