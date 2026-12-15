import Subthree.MeckeCloud

/-! The selected tuple contributes one point per position, with repetitions retained. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

def scatter (y : Fin k → Space) := ∑ j, Measure.dirac (y j)

lemma scatter_finite (y : Fin k → Space) : IsFiniteMeasure (scatter y) := by
  unfold scatter
  infer_instance

lemma scatter_meas : Measurable (scatter (k := k)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hb
  simp only [scatter,Measure.finsetSum_apply,Measure.dirac_apply' _ hb]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.indicator hb).comp (measurable_pi_apply j)

lemma scatter_full {y : Fin k → Space} (hy : y ∈ every k S) (hs : MeasurableSet S) :
    (scatter y).restrict S = scatter y := by
  apply Measure.ext
  intro B hb
  rw [Measure.restrict_apply hb,scatter,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  have hj := Set.mem_univ_pi.mp hy j
  rw [Measure.dirac_apply' _ (hb.inter hs),Measure.dirac_apply' _ hb]
  simp [Set.indicator,hj]

def Paths.original (D : Paths Ω) (G : Ω → Ξ) (z : Ω × (Fin k → Space)) : View Ξ k :=
  ⟨G z.1,fun s => D.cloud s z.1,fun s => D.cloud_finite s z.1,
    fun h => D.cloud_compat h z.1,z.2⟩

def Paths.inserted (D : Paths Ω) (G : Ω → Ξ) (z : Ω × (Fin k → Space)) : View Ξ k where
  reg := G z.1
  tuple := z.2
  points s := D.cloud s z.1 + (scatter z.2).restrict (visible s)
  finite s := by
    have := D.cloud_finite s z.1
    have := scatter_finite z.2
    infer_instance
  compat := by
    intro r s h
    rw [Measure.restrict_add,← D.cloud_compat h,Measure.restrict_restrict (visible_meas r),
      Set.inter_eq_self_of_subset_left (visible_mono h)]

end Subthree.Frob.Prefix
