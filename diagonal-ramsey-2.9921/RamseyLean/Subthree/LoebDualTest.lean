import Subthree.RunAssociationLimit

/-! Scalar independence of every pair of continuous linear images implies independence of the random vectors. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {X : Ω → G} {Y : Ω → H}

theorem indep_linear [IsFiniteMeasure ν] (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ (p : StrongDual ℝ G) (q : StrongDual ℝ H), IndepFun (p ∘ X) (q ∘ Y) ν) :
    IndepFun X Y ν := by
  apply (indepFun_iff_charFunDual_prod hx.aemeasurable hy.aemeasurable).mpr
  intro L
  let p := L.comp (ContinuousLinearMap.inl ℝ G H)
  let q := L.comp (ContinuousLinearMap.inr ℝ G H)
  have he : L ∘ (fun ω => (X ω,Y ω)) = fun ω => (p ∘ X) ω + (q ∘ Y) ω :=
    funext fun ω => (L.comp_inl_add_comp_inr (X ω,Y ω)).symm
  have hh := (hi p q).charFun_map_fun_add_eq_mul
    (p.measurable.comp hx).aemeasurable (q.measurable.comp hy).aemeasurable
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one,Measure.map_map L.measurable (hx.prodMk hy),
    Measure.map_map p.measurable hx,Measure.map_map q.measurable hy,he,hh]
  rfl

end Subthree.Frob.Loeb
