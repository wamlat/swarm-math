import Subthree.FourierRows
import Subthree.WindowBridge

/-! The ordinary tangent needs no Fourier estimate. For the sharper
one-column records only the seven one-dimensional claims occur. -/
noncomputable section
namespace Subthree.Marginal
open Real MeasureTheory Compare
open scoped ENNReal
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {a : Ramsey.Model Ω M} {b : Budget}

open Poisson

def Fee (a : Ramsey.Model Ω M) (j : Bool) (v : ℝ) :=
  ∃ K, Quadratic a j K ∧ 2*K ≤ v

def Tangent (b : Budget) : Prop :=
  ∃ x y : ℝ, b.u = 1 ∧ b.v = exp (x-b.s*y-log b.s) ∧ 0 < b.s ∧
    b.s*(1+y-x) = 1 ∧ b.P+b.Q < exp x*(1-x)

def OneRecord (a : Ramsey.Model Ω M) :=
  a.μ false = 0 ∧ ∃ b, Certificate a b ∧
    (Tangent b ∨ (Fee a true 1 ∧ ∃ r ∈ solo, r.Matches b))

variable [IsProbabilityMeasure μ]

lemma Fee.bound {j : Bool} {v : ℝ} (f : Fee a j v) (d : Laws a μ) (h : Prices a μ) :
    V (marginal a μ j) ≤ v := by
  obtain ⟨_,hk,hb⟩ := f
  exact (d.bound h hk).trans hb

lemma Tangent.lower (t : Tangent b) (d : Laws a μ)
    (h : Prices a μ) (hz : a.μ false = 0) : b.Lower a μ := by
  obtain ⟨x,y,hu,hv,hs,he,hgap⟩ := t
  let _ := marginal_prob (μ := μ) a true
  apply b.tangent_lower a μ hu hv hs he _ _ _ hgap
  · rw [product_law,d.inactive h hz,Measure.prod_dirac,
      integrable_map_measure measurable_fst.aestronglyMeasurable
        (measurable_id'.prodMk measurable_const).aemeasurable]
    exact (d true).int
  · rw [product_law,d.inactive h hz,Measure.prod_dirac,
      integral_map (measurable_id'.prodMk measurable_const).aemeasurable
        measurable_fst.aestronglyMeasurable]
    exact (d true).zero
  · rw [product_law,d.inactive h hz,Measure.prod_dirac,
      ae_map_iff (measurable_id'.prodMk measurable_const).aemeasurable
        (measurableSet_eq_fun measurable_snd measurable_const)]
    exact Filter.Eventually.of_forall (fun _ => rfl)

lemma SoloRow.lower (r : SoloRow) (hf : r.Valid) (hm : r.Matches b) (d : Laws a μ)
    (h : Prices a μ) (hz : a.μ false = 0) (f : Fee a true 1) : b.Lower a μ := by
  let _ := marginal_prob (μ := μ) a true
  unfold Budget.Lower
  rw [product_law,d.inactive h hz,Measure.prod_dirac,
    lintegral_map b.measurable (measurable_id'.prodMk measurable_const),
    lintegral_congr (r.align hm)]
  exact lt_of_le_of_lt (ENNReal.ofReal_mono hm.1)
    (hf _ (d true) (f.bound d h) (d.unit h true))

theorem OneRecord.lower (o : OneRecord a) (fourier : FourierBounds)
    (d : Laws a μ) (h : Prices a μ) : ∃ b, Certificate a b ∧ b.Lower a μ := by
  obtain ⟨hz,b,hb,hh⟩ := o
  refine ⟨b,hb,?_⟩
  rcases hh with t|⟨f,r,hr,hm⟩
  · exact t.lower d h hz
  · exact r.lower (fourier.single r hr) hm d h hz f

end Subthree.Marginal
