import Subthree.LoebJoint

/-! Express a nonnegative test integral over a set of types by iterated nonnegative integrals. -/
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

theorem conditional_nn (hy : AEMeasurable Y (pairLaw μ)) (hf : Measurable f)
    (hn : ∀ ω, 0 ≤ f ω) (hi : Integrable (fun x => f (Y x)) (pairLaw μ))
    {S : Set (Types p)} (hs : MeasurableSet S) :
    ENNReal.ofReal (∫ x in project p ⁻¹' S, f (Y x) ∂pairLaw μ) =
      ∫⁻ z in S, ∫⁻ ω, ENNReal.ofReal (f ω) ∂kernel μ p Y z ∂typesLaw μ p := by
  obtain ⟨ha,hb⟩ := conditional_int p hy hf hi
  rw [← conditional_on hy hf hi hs,
    ofReal_integral_eq_lintegral_ofReal ha.integrableOn
      (Eventually.of_forall fun _ => integral_nonneg hn)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hb] with z hz
  exact ofReal_integral_eq_lintegral_ofReal hz (Eventually.of_forall hn)

omit [∀ i, Nonempty (W i)] in
lemma square_bounded {L : ℝ} {F : ∀ i, W i → ℝ} (h : ∀ᶠ i in U, ∀ w, |F i w| ≤ L) :
    Square μ F := by
  refine ⟨L^2,?_⟩
  filter_upwards [h] with i hi
  rw [abs_of_nonneg ((μ i).mean_nonneg fun _ => sq_nonneg _)]
  apply Weights.mean_le
  intro w
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi w) 2

end Subthree.Frob.Loeb
