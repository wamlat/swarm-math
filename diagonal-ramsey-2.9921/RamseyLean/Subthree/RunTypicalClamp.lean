import Subthree.LikelihoodClampSpectrum

/-! The Frobenius distance to the spectrum clamped to the unit interval vanishes in probability. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}

theorem MixedHierarchy.typical_capped (he : 0 < ε) :
    ∀ᶠ X in G.typical, ‖X.matrix - X.capped.matrix‖ < ε := by
  let L := 2*(2/R.c)
  have hL : 0 < L := by have := R.hc; unfold L; positivity
  have hu := div_pos (half_pos he) hL
  filter_upwards [G.typical_negative (pow_pos (half_pos he) 2),
    G.typical_upper hu,G.typical_size] with X hn ha hl
  have hh := X.capped_error hu.le ha
  have hk := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (show ‖X.matrix‖ ≤ L from hl.2) 2) (sq_nonneg (ε/2/L))
  rw [← mul_pow _ L,div_mul_cancel₀ _ hL.ne'] at hk
  exact lt_of_pow_lt_pow_left₀ 2 he.le (by linarith only [hn,hh,hk,sq_nonneg ε])

theorem MixedHierarchy.capped_limit :
    Tendsto (fun X => ‖X.matrix - X.capped.matrix‖) G.typical (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using G.typical_capped he

end Subthree.Run
