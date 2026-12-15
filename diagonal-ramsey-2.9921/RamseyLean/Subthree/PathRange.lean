import Subthree.PathTrack

/-! The marks visible at each prefix form an initial segment with exactly the recorded length. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma Paths.visible_iff (D : Paths Ω) (r k : ℕ) (ω : Ω) :
    D.track k ω ∈ visible r ↔ k < (D.data ω r).size := by
  change cut r (D.track k ω) ≠ 0 ↔ _
  rw [D.cut_track]
  exact ⟨fun h => by_contra fun hn => h (dite_eq_right hn),(D.valid ω).1 r k⟩

lemma Paths.cut_at (D : Paths Ω) (r : ℕ) (ω : Ω) (k : Fin (D.data ω r).size) :
    cut r (D.track k.val ω) = (D.data ω r).tags k := by
  rw [D.cut_track,Snapshot.entry_val]

lemma Paths.range_meas (D : Paths Ω) (r : ℕ) : Measurable (fun ω => (D.data ω r).size) :=
  (measurable_of_countable Snapshot.size).comp ((measurable_pi_apply r).comp D.meas)

lemma Paths.size_mono (D : Paths Ω) (ω : Ω) (h : r ≤ s) :
    (D.data ω r).size ≤ (D.data ω s).size :=
  ((D.valid ω).2 r s h).1

lemma Paths.all_zero (D : Paths Ω) {k : ℕ} :
    D.track k ω = 0 ↔ ∀ r, (D.data ω r).size ≤ k := by
  have hh := Set.ext_iff.mp visible_union (D.track k ω)
  simp only [Set.mem_iUnion,Paths.visible_iff,Set.mem_compl_iff,Set.mem_singleton_iff] at hh
  simpa using not_congr hh.symm

end Subthree.Frob.Prefix
