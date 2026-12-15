import Subthree.RootedDominated

/-! The recovered limit is measurable and its integrals on events are limits of the finite integrals. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}

lemma Dominated.measurable (h : Dominated ρ F₁) : Measurable (pointLimit F₁) :=
  Measurable.liminf h.meas

lemma Dominated.integrable (h : Dominated ρ F₁) : Integrable (pointLimit F₁) ρ := by
  obtain ⟨B,hB,hh⟩ := h.majorant
  apply hB.mono' h.measurable.aestronglyMeasurable
  filter_upwards [h.limit,hh] with z hz h₁
  exact le_of_tendsto' hz.norm h₁

theorem Dominated.on_event (h : Dominated ρ F₁) (S : Set Z) :
    Tendsto (fun n => ∫ z in S, F₁ n z ∂ρ) atTop (𝓝 (∫ z in S, pointLimit F₁ z ∂ρ)) := by
  obtain ⟨B,hB,hh⟩ := h.majorant
  exact tendsto_integral_of_dominated_convergence B
    (fun n => (h.meas n).aestronglyMeasurable) hB.integrableOn
    (fun n => ae_restrict_of_ae (hh.mono fun z hz => hz n)) (ae_restrict_of_ae h.limit)

end Subthree.Frob.Tensor.Rooted
