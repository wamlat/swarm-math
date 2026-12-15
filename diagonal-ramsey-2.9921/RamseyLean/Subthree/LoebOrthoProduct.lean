import Subthree.LoebScalarLaplace

/-! Pairwise orthogonality within a joint Gaussian family factors the expectation of every finite product of single-coordinate tests. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

variable [IsProbabilityMeasure ν]

omit [Fintype J] in
lemma Family.indep_rest (h : Family ν H) {i : J} {s : Finset J}
    (ho : ∀ i j, i ≠ j → (∫ ω, H i ω * H j ω ∂ν) = 0) (hi : i ∉ s)
    {f : J → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) :
    IndepFun (fun ω => f i (H i ω)) (fun ω => ∏ j ∈ s, f j (H j ω)) ν := by
  have hb : IndepFun (block H fun _ : Unit => i) (block H (Subtype.val : s → J)) ν :=
    h.indep_blocks fun _ j => ho _ _ (by rintro rfl; exact hi j.property)
  have h₁ : Measurable (fun v : Unit → ℝ => f i (v ())) := (hf _).comp (measurable_pi_apply ())
  have h₂ : Measurable (fun v : s → ℝ => ∏ j, f j.val (v j)) :=
    Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
  have he : (fun v : s → ℝ => ∏ j, f j.val (v j)) ∘ block H Subtype.val =
      fun ω => ∏ j ∈ s, f j (H j ω) := by
    funext ω
    exact prod_finset_coe (fun j => f j (H j ω)) s
  rw [← he]
  exact hb.comp h₁ h₂

omit [Fintype J] in
theorem Family.product (h : Family ν H)
    (ho : ∀ i j, i ≠ j → (∫ ω, H i ω * H j ω ∂ν) = 0)
    {f : J → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) (s : Finset J) :
    (∫ ω, ∏ i ∈ s, f i (H i ω) ∂ν) = ∏ i ∈ s, ∫ ω, f i (H i ω) ∂ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    rw [(h.indep_rest ho hi hf).integral_fun_mul_eq_mul_integral,ih]
    · exact ((hf i).comp (h.meas i)).aestronglyMeasurable
    exact (Finset.measurable_prod _ fun j _ => (hf j).comp (h.meas j)).aestronglyMeasurable

end Subthree.Frob.Loeb
