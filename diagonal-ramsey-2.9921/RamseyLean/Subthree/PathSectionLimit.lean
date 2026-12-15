import Subthree.PathSectionRing

/-! Approximate a measurable tuple predicate by sections with summable error and eventual agreement almost everywhere. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {I H : Type}

theorem section_limit [Fintype I] (r : ℕ) (μ : Measure (I → Space)) [SFinite μ]
    {B : Set (I → Space)} (hb : MeasurableSet B) :
    ∃ T : ℕ → Set (I → Space), (∀ n, T n ∈ sections I r) ∧
      ∀ᵐ y ∂μ, ∀ᶠ n in atTop, (y ∈ T n ↔ y ∈ B) := by
  obtain ⟨ν,_,hac,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have huv : ∃ D, D.Countable ∧ D ⊆ sections I r ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr (sections_univ I r),by simp⟩
  obtain ⟨δ,hδ,hf⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  choose T ht hm using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (sections_ring I r) huv (sections_generate I r) hb (hδ n)
  refine ⟨T,ht,hac.ae_le ?_⟩
  have hl : (∑' n, ν (symmDiff (T n) B)) ≠ ⊤ :=
    ((ENNReal.tsum_le_tsum fun n => (hm n).le).trans_lt hf).ne
  filter_upwards [ae_eventually_notMem hl] with y hy
  filter_upwards [hy] with n hn
  rw [Set.mem_symmDiff] at hn
  tauto

end Subthree.Frob.Prefix
