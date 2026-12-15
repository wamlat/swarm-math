import Subthree.PointNormalize

/-! An insertion identity directly supplies the two mixture equations used for ordered trials. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Ramsey
variable {M : Type} [MeasurableSpace M] {rate : ℝ}
  {t : Trial Ω M} {κ : Measure (Ω × M)} {ν : Measure M}

def Removal (t : Trial Ω M) (P : Measure Ω) (κ : Measure (Ω × M)) (ν : Measure M) :=
  ∀ B, MeasurableSet B →
    (κ.restrict (Prod.snd ⁻¹' B)).map t.reduced = ν B • P.map t.raw

lemma Removal.selected (h : Removal t P κ ν) {m : Measure M}
    (hr : 0 ≤ rate) (he : ENNReal.ofReal rate ^ k • m = ν)
    (B : Set M) (hb : MeasurableSet B) (A : Set ℝ) :
    (κ.restrict (Prod.snd ⁻¹' B)).map t.reduced A =
      ∑' n, poisson rate (n+k) * (n+k).descFactorial k * (m B * P.map t.raw A) := by
  rw [h B hb,← he,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  simp_rw [poisson_shift]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,poisson_sum hr,mul_one,mul_assoc]

theorem Removal.split [IsProbabilityMeasure P] (h : Removal t P κ ν) {m : Measure M}
    (hr : 0 ≤ rate) (hm : IsProbabilityMeasure m) (he : ENNReal.ofReal rate ^ k • m = ν) :
    ∃ d : Split t P κ, d.k = k ∧ ENNReal.ofReal d.rate ^ k • d.m = ν := by
  refine ⟨⟨k,rate,hr,m,fun _ => P.map t.raw,hm,fun _ => ?_,?_,?_⟩,rfl,he⟩
  · exact ⟨by rw [Measure.map_apply t.rawMeas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  · intro A _
    rw [ENNReal.tsum_mul_right,poisson_sum hr,one_mul]
  exact fun B hb A _ => h.selected hr he B hb A

end Subthree.Frob.Prefix
