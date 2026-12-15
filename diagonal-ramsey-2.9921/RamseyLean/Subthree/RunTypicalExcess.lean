import Subthree.LikelihoodSampleTest

/-! Transfer a bounded test estimate on typical samples to the required reference excess over the original graph cells. -/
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
variable {φ : ℝ → ℝ} {n : ℕ} {N : ℝ}

theorem sample_excess (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (b : ℝ) :
    sampleMean h B (fun X => max (X.trial t n φ - b) 0) = referenceExcess h B t n φ b := by
  have hx (a : H.Label) (v : R.Col i) :
      (cellSample h B a v).trial t n φ = normalAverage h B t n φ a v := by
    rw [cellSample,Sample.trial,sampleOf_T,normalAverage,normalValue_eq]
    rfl
  simp only [sampleMean,referenceExcess,hx]

theorem MixedHierarchy.typical_excess (hφ : BoundedTest φ)
    (ha : ∀ᶠ X in G.typical, X.trial t n φ ≤ b + ε/2) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      referenceExcess (G.nested hkl) B t n φ b ≤ ε := by
  obtain ⟨K,hK⟩ := hφ.trial_bound t n
  filter_upwards [G.typical_average hK ha he] with k hk
  filter_upwards [hk] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B
  rw [← sample_excess]
  exact hi B

end Subthree.Run
