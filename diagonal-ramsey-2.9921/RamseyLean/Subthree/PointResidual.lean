import Subthree.PointRepresentation

/-! An approximation of the jump by any supported function controls the error of the corresponding compensated point sum. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}
variable [IsProbabilityMeasure P]
variable {Y : Ω → ℝ} {a : ℕ → ℕ} {u : ℕ → Space → ℝ}

theorem Represents.estimate (hr : Represents D P Y f) (hp : D.Law P)
    (hg : Supported (D.intensity P) r g) :
    eLpNorm (D.compensate P r g - Y) 2 P ≤ eLpNorm (g - f) 2 (D.intensity P) := by
  obtain ⟨m,v,hv,ht,he⟩ := hr.approx
  have hi := ((tendsto_const_nhds (x := eLpNorm (g-f) 2 (D.intensity P))).add ht).add he
  rw [add_zero,add_zero] at hi
  apply ge_of_tendsto hi
  refine Eventually.of_forall fun n => ?_
  apply (norm_triangle P _ (D.compensate P (m n) (v n)) _).trans
  rw [hp.distance hg (hv n)]
  apply add_le_add_left _ _
  rw [eLpNorm_sub_comm (v n) f]
  exact norm_triangle _ _ _ _

omit [IsProbabilityMeasure P] in
lemma Represents.congr (hr : Represents D P Y f) (hg : Measurable g)
    (he : f =ᵐ[D.intensity P] g) : Represents D P Y g := by
  obtain ⟨m,v,hv,ht,hy⟩ := hr.approx
  refine ⟨hg,hr.lp.ae_eq he,hr.residual,m,v,hv,?_,hy⟩
  exact ht.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

end Subthree.Frob.Prefix
