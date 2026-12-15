import Subthree.PathAttached

/-! Any measurable portion of a finite prefix gives a window for the marked comparison. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

lemma Paths.Law.restrict_finite (h : D.Law P) (r : ℕ) (S : Set Space) :
    IsFiniteMeasure ((D.intensity P).restrict (visible r ∩ S)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono Set.inter_subset_left).trans_lt (h.finite r)).ne

def Paths.Law.window (h : D.Law P) (r : ℕ) (hs : MeasurableSet S) : Poisson.Window Ω Space where
  intensity := (D.intensity P).restrict (visible r ∩ S)
  sigma := by
    have := h.restrict_finite r S
    infer_instance
  points := D.points r S
  samples := D.sample_meas r hs
  meas := D.points_meas r hs

lemma Paths.Law.local_window (h : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    (a : Ramsey.Model Ω Space) (hn : ∀ j y, 0 ≤ a.jump j y)
    (hb : ∀ j, ∃ c, ∀ y ∈ S, a.jump j y ≤ c) : Poisson.Local (h.window r hs) a := by
  refine ⟨h.restrict_finite r S,hn,fun j => ⟨a.jumpMeas j,?_⟩⟩
  obtain ⟨c,hc⟩ := hb j
  refine ⟨c,?_⟩
  change ∀ᵐ y ∂(D.intensity P).restrict (visible r ∩ S), |a.jump j y| ≤ c
  filter_upwards [ae_restrict_mem ((visible_meas r).inter hs)] with y hy
  rw [abs_of_nonneg (hn j y)]
  exact hc y hy.2

end Subthree.Frob.Prefix
