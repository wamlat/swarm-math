import Subthree.LoebLabel

/-! Integration of finite observations under the graph limit law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
  (μ : ∀ i, Weights (W i))

omit [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] in
lemma label_meas [Finite A] [MeasurableSpace B] (f : ∀ i, W i → A) (g : A → B) :
    Measurable fun x => g (label f x) := by
  intro S _
  change MeasurableSet (label f ⁻¹' (g ⁻¹' S))
  rw [label_set]
  exact measurable_lift _

lemma label_int [Fintype A] (f : ∀ i, W i → A) (g : A → ℝ) :
    Integrable (fun x => g (label f x)) (law μ) := by
  apply Integrable.of_bound (label_meas f g).aestronglyMeasurable (∑ a, ‖g a‖)
  exact Eventually.of_forall fun x =>
    single_le_sum (f := fun a => ‖g a‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma label_integral (P : Level W) (g : P.Label → ℝ) :
    (∫ x, g (label P.tag x) ∂law μ) = (P.law μ).mean g := by
  have he (a : P.Label) : lift (P.event a) = label P.tag ⁻¹' {a} :=
    (label_set P.tag {a}).symm
  have ht (x : Point W) : g (label P.tag x) =
      ∑ a, (lift (P.event a)).indicator (fun _ => g a) x := by
    simp only [he,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff]
    simp
  simp_rw [ht]
  rw [integral_finsetSum _ (fun a _ => (integrable_const _).indicator (measurable_lift _))]
  simp only [integral_indicator (measurable_lift _),setIntegral_const,measureReal_def,law_lift,
    ENNReal.toReal_ofReal (prob_nn μ _),smul_eq_mul,Weights.mean,Level.law]

lemma label_limit [Fintype A] (f : ∀ i, W i → A) (g : A → ℝ) :
    Tendsto (fun i => (μ i).mean (fun w => g (f i w))) U
      (𝓝 (∫ x, g (label f x) ∂law μ)) := by
  let P : Level W := ⟨A,f⟩
  rw [label_integral μ P g]
  exact P.law_lim μ g

end Subthree.Frob.Loeb
