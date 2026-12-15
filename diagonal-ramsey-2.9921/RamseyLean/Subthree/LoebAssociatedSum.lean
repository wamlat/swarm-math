import Subthree.LoebTranslate

/-! Association survives addition of an independent associated pair. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
variable {α β : Measure Plane}

def addPair (w : Plane × Plane) : Plane := (w.1.1+w.2.1,w.1.2+w.2.2)

theorem associated_sum [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (ha : Compare.Associated α) (hb : Compare.Associated β) :
    Compare.Associated ((α.prod β).map addPair) := by
  have h₁ : Measurable (fun w : Plane × Plane => w.1.1+w.2.1) := by fun_prop
  have h₂ : Measurable (fun w : Plane × Plane => w.1.2+w.2.2) := by fun_prop
  apply (association_iff h₁ h₂).mpr
  intro f g hf hg hf' hg'
  have hh : Measurable (fun w : Plane × Plane => f (w.1.1+w.2.1) * g (w.1.2+w.2.2)) :=
    (hf.comp h₁).mul (hg.comp h₂)
  rw [translate_integral α β measurable_fst hf,translate_integral α β measurable_snd hg,
    lintegral_prod _ hh.aemeasurable]
  refine (test_iff.mp ha _ _ (translate_meas β measurable_fst hf)
    (translate_meas β measurable_snd hg) (translate_mono β Prod.fst hf')
    (translate_mono β Prod.snd hg')).trans ?_
  apply lintegral_mono
  intro x
  exact test_iff.mp hb (fun t => f (x.1+t)) (fun t => g (x.2+t))
    (hf.comp (measurable_const.add measurable_id))
    (hg.comp (measurable_const.add measurable_id))
    (fun _ _ h => hf' (add_le_add_right h _)) (fun _ _ h => hg' (add_le_add_right h _))

theorem associated_indep [IsProbabilityMeasure ν] {G Q : Ω → Plane}
    (hg : Measurable G) (hq : Measurable Q) (hi : IndepFun G Q ν)
    (ha : Compare.Associated (ν.map G)) (hb : Compare.Associated (ν.map Q)) :
    Compare.Associated (ν.map fun ω => G ω + Q ω) := by
  have ht := associated_sum ha hb
  rw [← hi.map_prod_eq_prod_map_map hg.aemeasurable hq.aemeasurable,
    Measure.map_map (by unfold addPair; fun_prop) (hg.prodMk hq)] at ht
  exact ht

end Subthree.Frob.Loeb
