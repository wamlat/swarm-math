import Subthree.BiasFinite

/-! Equality of the restricted laws on all finite projections proves independence from the complete array. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}

lemma indep_restrict {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {X : Ω → E} {Y : Ω → F} (hy : Measurable Y) :
    IndepFun X Y ν ↔ ∀ U, MeasurableSet U →
      (ν.restrict (X ⁻¹' U)).map Y = ν (X ⁻¹' U) • ν.map Y := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro h U hu
    ext V hv
    rw [Measure.map_apply hy hv,Measure.restrict_apply (hy hv),Set.inter_comm,h U V hu hv,
      Measure.smul_apply,Measure.map_apply hy hv,smul_eq_mul]
  intro h U V hu hv
  have hh := congrArg (fun μ : Measure F => μ V) (h U hu)
  simpa only [Measure.map_apply hy hv,Measure.restrict_apply (hy hv),
    Measure.smul_apply,smul_eq_mul,Set.inter_comm (Y ⁻¹' V)] using hh

theorem indep_project [IsFiniteMeasure ν] {E : Type} [MeasurableSpace E]
    {X : Ω → E} {Y : Ω → K → ℕ} (hy : Measurable Y)
    (hi : ∀ S, IndepFun X (Poisson.project S ∘ Y) ν) : IndepFun X Y ν := by
  apply (indep_restrict hy).mpr
  intro U hu
  apply Poisson.project_ext ∅
  intro S _
  rw [Measure.map_map (Poisson.project_meas S) hy,
    Measure.map_smul _ (Poisson.project_meas S).aemeasurable,Measure.map_map (Poisson.project_meas S) hy]
  exact (indep_restrict ((Poisson.project_meas S).comp hy)).mp (hi S) U hu

end Subthree.Frob.Loeb.Bias
