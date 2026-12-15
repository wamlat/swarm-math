import Subthree.WindowComplete

/-! All uncoloured tallies are independent of the outside score, including when the window has intensity zero. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}
open Compare Poisson
variable [IsProbabilityMeasure P] {a : Ramsey.Model Ω Space}

theorem Paths.Law.free (hp : D.Law P) (hi : D.Independent P (pair a))
    (hb : ∀ j, Represents D P (a.residual j) (a.jump j)) (r : ℕ) (hs : MeasurableSet S) :
    Free (hp.window r hs) P a := by
  intro k H hH
  have hc := hp.completeSelection hi hb r hs
  exact (hc.independent hs (rest_meas _ _) hH).map_prod_eq_prod_map_map
    (rest_meas _ _).aemeasurable (D.statistic_meas r hs hH).aemeasurable

end Subthree.Frob.Prefix
