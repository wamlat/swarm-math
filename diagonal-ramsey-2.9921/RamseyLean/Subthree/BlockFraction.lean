import Subthree.FractionLaw

/-! The angular fraction of a block is independent of its energy
and of all coordinates outside it, jointly. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale
open _root_.Subthree.Regular.Frame
variable {m : ℕ}

namespace Cut
variable {s : Finset (Fin m)}

def sub (s : Finset (Fin m)) (x : Fin m → ℝ) (i : s) := x i

lemma sub_meas (s : Finset (Fin m)) : Measurable (sub s) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

lemma sub_law (s : Finset (Fin m)) : (stdLaw (Fin m)).map (sub s) = stdLaw s := by
  let G := standardFrame m
  rw [← G.vector_law,Measure.map_map (sub_meas _) G.vector_measurable]
  exact G.block_law (f := fun i : s => i.val) Subtype.val_injective

lemma divided (s : Finset (Fin m)) :
    (stdLaw (Fin m)).map (fun x => (sub s x,sub sᶜ x)) = (stdLaw s).prod (stdLaw (↥sᶜ)) := by
  have ha := standard_coordinates (Fin m)
  have he : IndepFun (sub s) (sub sᶜ) (stdLaw (Fin m)) := by
    exact ha.independent.indepFun_finset s sᶜ disjoint_compl_right ha.meas
  rw [he.map_prod_eq_prod_map_map (sub_meas s).aemeasurable
    (sub_meas _).aemeasurable,sub_law,sub_law]

abbrev Info (s : Finset (Fin m)) := ℝ × ((↥sᶜ) → ℝ)

def info (s : Finset (Fin m)) (x : Fin m → ℝ) : Info s := (energy (sub s x),sub sᶜ x)

def data (i : s) (x : Fin m → ℝ) := (ratio i (sub s x),info s x)

lemma data_meas (i : s) : Measurable (data i) :=
  ((ratio_meas i).comp (sub_meas _)).prodMk
    ((energy_meas.comp (sub_meas _)).prodMk (sub_meas _))

theorem joint {k : ℕ} (i : s) (hk : s.card = k+2) :
    (stdLaw (Fin m)).map (data i) =
      (Tilt.Angular.law k).prod (((stdLaw s).map energy).prod (stdLaw (↥sᶜ))) := by
  let f := fun x : s → ℝ => (ratio i x,energy x)
  have h : (stdLaw s).map f = (Tilt.Angular.law k).prod ((stdLaw s).map energy) := by
    unfold f
    rw [(free_coord i).map_prod_eq_prod_map_map (ratio_meas i).aemeasurable
      energy_meas.aemeasurable,fraction_law i (k := k) (by simpa using hk)]
  have hm : Measurable f := (ratio_meas i).prodMk energy_meas
  have : IsProbabilityMeasure ((stdLaw s).map energy) :=
    (Measure.isProbabilityMeasure_map_iff energy_meas.aemeasurable).mpr inferInstance
  rw [← Measure.prodAssoc_prod,← h,← Measure.map_id (μ := stdLaw (↥sᶜ)),
    Measure.map_prod_map _ _ hm measurable_id,← divided,
    Measure.map_map (hm.prodMap measurable_id) ((sub_meas _).prodMk (sub_meas _)),
    Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hm.prodMap measurable_id).comp ((sub_meas _).prodMk (sub_meas _)))]
  rfl

theorem zero {k : ℕ} (i : s) (hk : s.card = k+2) (f : ℝ × Info s → ℝ) (hm : Measurable f)
    (hz : ∀ q, (∫ b, f (b,q) ∂Tilt.Angular.law k) = 0) :
    (∫ x, f (data i x) ∂stdLaw (Fin m)) = 0 := by
  rw [← integral_map (data_meas i).aemeasurable hm.aestronglyMeasurable,joint i hk]
  have : IsProbabilityMeasure ((stdLaw s).map energy) :=
    (Measure.isProbabilityMeasure_map_iff energy_meas.aemeasurable).mpr inferInstance
  by_cases h : Integrable f ((Tilt.Angular.law k).prod
    (((stdLaw s).map energy).prod (stdLaw (↥sᶜ))))
  · rw [integral_prod_symm f h]
    simp only [hz,integral_zero]
  exact integral_undef h

end Cut
end Rescale
end Subthree.Regular
