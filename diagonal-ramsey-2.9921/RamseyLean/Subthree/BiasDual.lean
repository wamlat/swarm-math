import Subthree.BiasProjection

/-! The joint law is a product if each projected sum has its independent law. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
  [IsProbabilityMeasure ν]

theorem indep_of_linear {A : Ω → E} {B : Ω → F} (ha : Measurable A) (hb : Measurable B)
    (h : ∀ (L : StrongDual ℝ E) (K : StrongDual ℝ F),
      ν.map (fun ω => L (A ω) + K (B ω)) =
        (ν.prod ν).map (fun ω => L (A ω.1) + K (B ω.2))) : IndepFun A B ν := by
  rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable,
    Measure.map_prod_map ν ν ha hb]
  apply Measure.ext_of_charFunDual
  funext L
  have he (x : E) (y : F) :
      L (x,y) = L (x,0) + L (0,y) := by rw [← map_add]; simp
  have hg : (ν.map (fun ω => (A ω,B ω))).map L =
      ((ν.prod ν).map (Prod.map A B)).map L := by
    rw [Measure.map_map L.continuous.measurable (ha.prodMk hb),
      Measure.map_map L.continuous.measurable (ha.prodMap hb)]
    have hh := h (L.comp (.inl ℝ E F)) (L.comp (.inr ℝ E F))
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply,← he] using! hh
  have hc := congrArg (fun μ => charFunDual μ (ContinuousLinearMap.id ℝ ℝ)) hg
  simpa only [charFunDual_map,ContinuousLinearMap.id_comp] using hc

end Subthree.Frob.Loeb.Bias
