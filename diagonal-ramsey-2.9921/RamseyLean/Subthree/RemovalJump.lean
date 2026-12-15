import Subthree.RemovalSingleton

/-! The mean score summed over selected points is the integral of the signed jump, with no conditioning on colour. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
open Ramsey Compare
variable {M : Type} [MeasurableSpace M] {τ : Trial Ω M} {κ : Measure (Ω × M)}
  {Λ : Measure M} {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}
variable [IsProbabilityMeasure P]

theorem Paths.Law.jump_mean (hp : D.Law P) (hi : D.Independent P (pair a))
    (hb : ∀ j, Represents D P (a.residual j) (a.jump j)) (hc : Centered P a j 0)
    (r : ℕ) (hs : MeasurableSet S) :
    Integrable (fun ω => D.number r S ω * a.totalScore j ω) P ∧
      (∫ ω, D.number r S ω * a.totalScore j ω ∂P) =
        ∫ y in visible r ∩ S, a.jump j y ∂D.intensity P := by
  have he := hp.stat_center hc hs (hp.removes hi hb r hs j 0 1)
  rw [D.stat_one] at he
  have := hp.restrict_finite r S
  have hj : IntegrableOn (a.jump j) (visible r ∩ S) (D.intensity P) :=
    ((hb j).lp.restrict _).integrable (by norm_num)
  obtain ⟨ht,hu⟩ := D.first P r hs (hb j).meas hj
  have hl := he.1.add ht
  rw [sub_add_cancel] at hl
  refine ⟨hl,?_⟩
  have hw := he.2
  rw [integral_sub' hl ht,hu,sub_eq_zero] at hw
  exact hw

end Subthree.Frob.Prefix
