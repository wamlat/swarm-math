import Subthree.WindowSlice

/-! Under the attached law a full tuple records every tally, weighted by the number of orderings. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}

theorem Paths.slice_mass (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (hH : Measurable H) (m : ℕ) {E : Set Ω} (he : MeasurableSet E)
    {B : Set ℝ≥0∞} (hb : MeasurableSet B) :
    D.joint r S m P (D.slice r S m E ×ˢ (allTally H ⁻¹' B)) =
      arrangements m * P (D.slice r S m E ∩ D.statistic r S H ⁻¹' B) := by
  have hm := D.slice_meas r hs m he
  have hx := hm.prod (allTally_meas m hH hb)
  rw [← lintegral_indicator_one hx,D.joint_integral r hs P
    (f := (D.slice r S m E ×ˢ (allTally H ⁻¹' B)).indicator 1)
      (measurable_const.indicator hx)]
  simp_rw [D.enumerated_sum]
  exact lintegral_indicator_const (hm.inter (D.statistic_meas r hs hH hb)) _

lemma Paths.slice_union (D : Paths Ω) (r : ℕ) (S : Set Space) (E : Set Ω) :
    ⋃ m, D.slice r S m E = E := by
  ext ω
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨D.population r S ω,h,rfl⟩⟩

lemma Paths.slice_disjoint (D : Paths Ω) (r : ℕ) (S : Set Space) (E : Set Ω) :
    Pairwise (Function.onFun Disjoint (fun m => D.slice r S m E)) :=
  fun _ _ hn => Set.disjoint_left.mpr fun _ ha hb => hn (Eq.trans (Eq.symm ha.2) hb.2)

end Subthree.Frob.Prefix
