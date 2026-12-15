import Subthree.MeckeMatching

/-! The attached integral on a prefix box weights the original outcome by the number of matching choices. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}
open ProbabilityTheory Poisson
variable {G : Ω → Ξ}

theorem Paths.box_integral (D : Paths Ω) (r : ℕ) (a : Fin k → Mark s) (P : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Prod.snd ⁻¹' box a, f z.1 ∂D.joint r Set.univ k P =
      ∫⁻ ω, ((D.matching r a ω).card:ℝ≥0∞) * f ω ∂P := by
  have hm : MeasurableSet ((Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' box a) :=
    (box_meas _).preimage measurable_snd
  rw [← lintegral_indicator hm,D.joint_integral r MeasurableSet.univ P
    (f := (Prod.snd ⁻¹' box a).indicator (fun z => f z.1)) ((hf.comp measurable_fst).indicator hm)]
  apply lintegral_congr
  intro ω
  rw [addUp,D.members_all,matching,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro t _
  simp only [Set.indicator,Set.mem_preimage]

def Paths.draw (D : Paths Ω) (r k : ℕ) (P : Measure Ω) :=
  Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r))

lemma Paths.Law.draw_finite (hp : D.Law P) (r k : ℕ) : IsFiniteMeasure (D.draw r k P) := by
  have : IsFiniteMeasure ((D.intensity P).restrict (visible r)) :=
    isFiniteMeasure_restrict.mpr (hp.finite r).ne
  unfold draw
  infer_instance

end Subthree.Frob.Prefix
