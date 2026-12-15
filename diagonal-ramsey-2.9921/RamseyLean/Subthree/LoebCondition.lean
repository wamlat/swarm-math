import Subthree.LoebAtomTest

/-! The regular conditional probability of a standard Borel observation given the pair of types. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}

abbrev kernel (μ : ∀ i, Weights (W i)) (p : ℕ → Level W) (Y : Point (Pair W) → Ω) :=
  condDistrib Y (project p) (pairLaw μ)

lemma conditional_int (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    (hf : Measurable f) (hi : Integrable (fun x => f (Y x)) (pairLaw μ)) :
    Integrable (fun z => ∫ ω, f ω ∂kernel μ p Y z) (typesLaw μ p) ∧
      ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) := by
  have hp := (project_meas p).aemeasurable (μ := pairLaw μ)
  have ht : Integrable (fun a : Types p × Ω => f a.2)
      ((pairLaw μ).map fun x => (project p x,Y x)) :=
    (integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable
      (hp.prodMk hy)).mpr hi
  exact ⟨ht.integral_condDistrib_map hp hy,ht.condDistrib_ae_map hp hy⟩

theorem conditional_on (hy : AEMeasurable Y (pairLaw μ)) (hf : Measurable f)
    (hi : Integrable (fun x => f (Y x)) (pairLaw μ)) {S : Set (Types p)} (hs : MeasurableSet S) :
    (∫ z in S, ∫ ω, f ω ∂kernel μ p Y z ∂typesLaw μ p) =
      ∫ x in project p ⁻¹' S, f (Y x) ∂pairLaw μ := by
  have h := project_meas p
  rw [typesLaw,setIntegral_map hs (conditional_int p hy hf hi).1.aestronglyMeasurable
    h.aemeasurable]
  apply Eq.trans _ (setIntegral_condExp h.comap_le hi
    (MeasurableSpace.measurableSet_comap.mpr ⟨S,hs,rfl⟩))
  exact integral_congr_ae (ae_restrict_of_ae
    (condExp_ae_eq_integral_condDistrib h hy hf.stronglyMeasurable hi).symm)

end Subthree.Frob.Loeb
