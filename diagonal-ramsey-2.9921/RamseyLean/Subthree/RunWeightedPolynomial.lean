import Subthree.RunMeasurementPolynomial

/-! Uniform polynomial form of Section 30 weighted moment transfer with the ordinary independent normal reference. -/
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
variable {d p q : ℕ}
open FactorTerm
open Regular MeasureTheory
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
variable {A : Type} [Fintype A]

theorem MixedHierarchy.weighted_polynomial (k : ℕ) (ds : A → List ℕ)
    (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ (w : (G.levels l).Label → R.Row i → ℝ) (c : A → (G.levels l).Label → R.Col i → ℝ),
        (∀ a v, |w a v| ≤ 1) → (∀ s a v, |c s a v| ≤ b) →
        polynomialLoss (G.nested hkl) B ds w c < ε := by
  let r := (Fintype.card A : ℝ)*b
  have hr : 0 < r+1 := by unfold r; positivity
  have hd := div_pos he hr
  filter_upwards [eventually_all.mpr fun s =>
    G.weighted_measurements k (ds s) hd] with l hl
  intro hkl
  filter_upwards [eventually_all.mpr fun s => hl s hkl] with i hi B w c hw hc
  apply (polynomialLoss_le _ B ds w c hc).trans_lt
  apply (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hi s B w hw).le hb).trans_lt
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,div_lt_iff₀ hr]
  unfold r
  linarith only [he]

end Subthree.Run
