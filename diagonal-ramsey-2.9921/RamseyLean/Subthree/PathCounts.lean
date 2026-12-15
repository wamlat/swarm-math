import Subthree.PathRestriction

/-! Every such window satisfies the unweighted factorial moment identities of the comparison theorem. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

theorem Paths.Law.counts (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S) :
    Poisson.Counts P (D.tuples r S) ((D.intensity P).restrict (visible r ∩ S)) := by
  intro k f hf
  rw [← D.joint_tally r hs P hf,← hp.marginal r k hs,lintegral_map hf measurable_snd]

theorem Paths.Law.joint_finite (hp : D.Law P) (r k : ℕ) (hs : MeasurableSet S) :
    IsFiniteMeasure (D.joint r S k P) := by
  have := hp.restrict_finite r S
  apply (Measure.isFiniteMeasure_map_iff (f := Prod.snd) measurable_snd.aemeasurable).mp
  rw [hp.marginal r k hs]
  infer_instance

def Paths.rate (D : Paths Ω) (P : Measure Ω) : Measure Space :=
  if D.Law P then D.intensity P else 0

lemma Paths.Law.rate_eq (hp : D.Law P) : D.rate P = D.intensity P := ite_eq_left hp

lemma Paths.rate_sigma (D : Paths Ω) (P : Measure Ω) : SigmaFinite (D.rate P) := by
  by_cases hp : D.Law P
  · rw [hp.rate_eq]
    exact hp.sigma
  rw [rate,ite_eq_right hp]
  infer_instance

end Subthree.Frob.Prefix
