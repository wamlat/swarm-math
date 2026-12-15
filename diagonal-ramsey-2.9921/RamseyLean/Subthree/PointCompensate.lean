import Subthree.PointSupport

/-! For a function supported on one prefix its compensated sum is unchanged by any enlargement. -/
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

def Paths.compensate (D : Paths Ω) (P : Measure Ω) (r : ℕ) (f : Space → ℝ) :=
  D.total r Set.univ f - fun _ => ∫ y, f y ∂D.intensity P

lemma Supported.center (hf : Supported (D.intensity P) r f) :
    D.center P r Set.univ f = D.compensate P r f := by
  ext ω
  rw [Paths.center,Set.inter_univ,hf.integral]
  rfl

lemma Supported.enlarge (hf : Supported (D.intensity P) r f) (h : r ≤ s) :
    D.compensate P r f = D.compensate P s f := by
  ext ω
  rw [Paths.compensate,Paths.compensate,Pi.sub_apply,Pi.sub_apply,
    D.total_same h hf.vanishes]

lemma Supported.difference (hf : Supported (D.intensity P) r f)
    (hg : Supported (D.intensity P) s g) :
    D.compensate P r f - D.compensate P s g = D.compensate P (max r s) (f-g) := by
  rw [hf.enlarge (le_max_left _ s),hg.enlarge (le_max_right r _)]
  ext ω
  simp only [Paths.compensate,Pi.sub_apply,Paths.total_sub,
    integral_sub hf.integrable hg.integrable]
  ring

lemma Supported.mean [IsProbabilityMeasure P] (hf : Supported (D.intensity P) r f) :
    ∫ ω, D.compensate P r f ω ∂P = 0 := by
  obtain ⟨hi,he⟩ := D.first P r MeasurableSet.univ hf.meas hf.integrable.integrableOn
  rw [Set.inter_univ,hf.integral] at he
  simp only [Paths.compensate,Pi.sub_apply]
  rw [integral_sub hi (integrable_const _),he]
  simp

end Subthree.Frob.Prefix
