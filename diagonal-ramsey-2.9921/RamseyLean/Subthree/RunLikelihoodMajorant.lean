import Subthree.LikelihoodLossOrder

/-! A single polynomial comparison applies simultaneously to all cells and columns of a graph run. -/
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
variable {v : R.Row i → R.Col i → ℝ} {N D' : ℝ} {φ : ℝ → ℝ}
open Regular.Frame
variable {g g' : ScalarTest}

def transform (φ : ℝ → ℝ) (f : ScalarTest) : ScalarTest := fun s τ u => φ (f s τ u)

def Dominates (R : Run P) (f g : ScalarTest) (ε : ℝ) :=
  ∀ {D H : Level R.Row} {i : ℕ} {j : Bool} {Z : Projector R.Row}
    {y : ∀ i, R.Row i → Vec (R.quadIndex i)} {δ : ℝ}
    (h : H.Finer D) (B : R.CellCharts Z j y δ H i) (a : H.Label) (v : R.Col i),
    (∀ x, scalarValue h B f a v x ≤ scalarValue h B g a v x) ∧
      (∫ w, normalValue h B g a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i)) ≤
        (∫ w, normalValue h B f a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i)) + ε

theorem dominates_poly (R : Run P) (hf : Poly f) (hφ : BoundedTest φ) (he : 0 < ε) :
    ∃ g, Poly g ∧ R.Dominates (transform φ f) g ε := by
  have hc : 0 < 2/R.c := by have := R.hc; positivity
  obtain ⟨g,hg,h₁,h₂⟩ := hf.majorant (by positivity : 0 ≤ 2*(2/R.c)) hφ he
  refine ⟨g,hg,?_⟩
  intro D H i j Z y δ h B a v
  have ht := block_sizes h B a v
  refine ⟨fun x => h₁ _ _ (measured h B a v x) (cell_box h B a v),?_⟩
  rw [normalValue_eq,normalValue_eq]
  exact h₂ _ _ (ht.1.trans (by linarith)) ht.2 (quadMatrix_symm h B a v)

end Subthree.Run
