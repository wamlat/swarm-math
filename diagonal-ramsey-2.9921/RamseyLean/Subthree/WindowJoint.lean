import Subthree.WindowUnchanged

/-! Under full tuple selection the joint law shifts the population by the tuple length and preserves the outside variable. -/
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

theorem Paths.Law.outside_joint (hp : D.Law P) (hi : D.Independent P (pair a))
    (hb : ∀ j, Represents D P (a.residual j) (a.jump j)) (r m : ℕ) (hs : MeasurableSet S) :
    (D.joint r S m P).map (fun z =>
      (rest (hp.window r hs) a z.1,(D.population r S z.1:ℝ≥0∞),z.2)) =
    (P.prod (D.drawOn r S m P)).map (fun z =>
      (rest (hp.window r hs) a z.1,(D.population r S z.1:ℝ≥0∞) + m,z.2)) := by
  have ht := hp.transport (pair_meas a) hi hb r m hs
    ((View.outside_meas (D.intensity P) r hs a.jumpMeas).prodMk
      (((View.amount_meas r hs).prodMk View.tuple_meas).comp measurable_fst))
  refine Eq.trans ?_ (ht.trans (Measure.map_congr ?_))
  · simp only [hp.outside_original a r hs,Function.comp_apply,D.original_amount]
    rfl
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hp.drawOn_mem r m hs)] with z hz
  simp only [Function.comp_apply,hp.outside_inserted a r hs z hz,
    D.inserted_amount (pair a) r S z hz]
  rfl

end Subthree.Frob.Prefix
