import Subthree.RootedFastSequence

/-! Summability of mean absolute errors gives almost sure summability and an integrable majorant. -/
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

lemma finite_sum (hm : ∀ n, Measurable (F₁ n)) (hi : ∀ n, Integrable (F₁ n) ρ)
    (hs : Summable fun n => ∫ z, |F₁ n z| ∂ρ) :
    (∫⁻ z, ∑' n, ‖F₁ n z‖ₑ ∂ρ) ≠ ⊤ := by
  rw [lintegral_tsum (fun n => (hm n).enorm.aemeasurable)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _),Real.norm_eq_abs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun z => abs_nonneg _)) hs]
  exact ENNReal.ofReal_ne_top

theorem sum_majorant (hm : ∀ n, Measurable (F₁ n)) (hi : ∀ n, Integrable (F₁ n) ρ)
    (hs : Summable fun n => ∫ z, |F₁ n z| ∂ρ) :
    (∀ᵐ z ∂ρ, Summable fun n => |F₁ n z|) ∧ Integrable (fun z => ∑' n, |F₁ n z|) ρ := by
  have ht := finite_sum hm hi hs
  have hf : Measurable fun z => ∑' n, ‖F₁ n z‖ₑ :=
    Measurable.tsum fun n => (hm n).enorm
  have he : ∀ᵐ z ∂ρ, Summable fun n => |F₁ n z| := by
    filter_upwards [ae_lt_top hf ht] with z hz
    simpa only [← ofReal_norm,ENNReal.toReal_ofReal (abs_nonneg _),Real.norm_eq_abs] using ENNReal.summable_toReal hz.ne
  refine ⟨he,(integrable_toReal_of_lintegral_ne_top hf.aemeasurable ht).congr ?_⟩
  filter_upwards [he] with z hz
  simp only [← ofReal_norm,Real.norm_eq_abs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg _) hz,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => abs_nonneg _)]

end Subthree.Frob.Tensor.Rooted
