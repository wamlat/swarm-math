import Subthree.MeckeDeleted

/-! The full removal identity follows from the prefix independence and the two jump representations. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}
variable {f g : Space → ℝ} {y : Fin k → Space}
variable [IsProbabilityMeasure P] {Y : Ω → ℝ} {φ : ℕ → ℕ}
open Compare Ramsey
variable {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

theorem Paths.Law.removes (hp : D.Law P) (hi : D.Independent P (pair a))
    (hb : ∀ j, Represents D P (a.residual j) (a.jump j)) (r : ℕ) (hs : MeasurableSet S)
    (j : Bool) (t : ℝ) (k : ℕ) : D.Removes P a r S j t k := by
  let T := a.ordered j t k
  have ht := hp.transport (pair_meas a) hi hb r k hs
    ((View.deleted_meas a j t).prodMk (View.tuple_meas.comp measurable_fst))
  have he : (D.joint r S k P).map (fun z => (T.reduced z,z.2)) =
      (P.prod (D.drawOn r S k P)).map (fun z => (T.raw z.1,z.2)) := by
    simp only [D.deleted_original,D.deleted_inserted] at ht
    exact ht
  intro B hB
  have := hp.drawOn_finite r k S
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply T.reducedMeas hA,Measure.restrict_apply (T.reducedMeas hA),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply T.rawMeas hA]
  have hm := congrArg (fun m : Measure (ℝ × (Fin k → Space)) => m (A ×ˢ B)) he
  rw [Measure.map_apply (T.reducedMeas.prodMk measurable_snd) (hA.prod hB),
    Measure.map_apply (f := fun z : Ω × (Fin k → Space) => (T.raw z.1,z.2)) ((T.rawMeas.comp measurable_fst).prodMk measurable_snd) (hA.prod hB)] at hm
  exact hm.trans ((Measure.prod_prod (T.raw ⁻¹' A) B).trans (mul_comm _ _))

end Subthree.Frob.Prefix
