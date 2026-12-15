import Subthree.RemovalCenter

/-! The centred identity for signed jumps holds for any tuple length and any measurable set of marks. -/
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

theorem Paths.Law.reduced_center (hp : D.Law P) (hc : Centered P a j t)
    (hr : D.Removes P a r S j t k) {B : Set (Fin k → Space)}
    (hb : MeasurableSet B) :
    IntegrableOn (a.ordered j t k).reduced (Prod.snd ⁻¹' B) (D.joint r S k P) ∧
      (∫ z in Prod.snd ⁻¹' B, (a.ordered j t k).reduced z ∂D.joint r S k P) = 0 := by
  have := hp.drawOn_finite r k S
  exact Removal.center (Λ := D.drawOn r S k P) hr hc.1 hc.2 hb

theorem Paths.Law.stat_center (hp : D.Law P) (hc : Centered P a j t)
    (hs : MeasurableSet S) (hr : D.Removes P a r S j t k) :
    Integrable (D.stat r S (a.ordered j t k).reduced) P ∧
      (∫ ω, D.stat r S (a.ordered j t k).reduced ω ∂P) = 0 := by
  have he := hp.reduced_center hc hr MeasurableSet.univ
  rw [Set.preimage_univ,integrableOn_univ,setIntegral_univ] at he
  obtain ⟨hi,hm⟩ := D.stat_integral r hs P (a.ordered j t k).reducedMeas he.1
  exact ⟨hi,hm.trans he.2⟩

end Subthree.Frob.Prefix
