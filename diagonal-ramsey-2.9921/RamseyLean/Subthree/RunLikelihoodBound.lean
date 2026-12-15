import Subthree.LikelihoodMeanLoss

/-! A cell and column independent bound on the Gaussian integral of a polynomial test. -/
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

lemma normalValue_eq (f : ScalarTest) (a : H.Label) (v : R.Col i) :
    normalValue h B f a v = standardTest f (linBlock h B a v) (quadMatrix h B a v) := by
  funext w
  have he : gaussianMeasurement h B a v w =
      reading (linBlock h B a v) (quadMatrix h B a v) w := by
    funext n
    cases n <;> rfl
  rw [normalValue,he]
  rfl

theorem normal_bound (R : Run P) (hf : Poly f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D H : Level R.Row} {i : ℕ} {j : Bool} {Z : Projector R.Row}
      {y : ∀ i, R.Row i → Vec (R.quadIndex i)} {δ : ℝ}
      (h : H.Finer D) (B : R.CellCharts Z j y δ H i) (a : H.Label) (v : R.Col i),
      (∫ w, normalValue h B f a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i)) ≤ C := by
  have hc : 0 < 2/R.c := by have := R.hc; positivity
  obtain ⟨C,hC,ht⟩ := hf.normal_bound (by positivity : 0 ≤ 2*(2/R.c))
  refine ⟨C,hC,?_⟩
  intro D H i j Z y δ h B a v
  have hu := block_sizes h B a v
  have he := ht _ _ (hu.1.trans (by linarith)) hu.2 (quadMatrix_symm h B a v)
  have hi := normal_integrable h B hf a v
  rw [normalValue_eq] at hi ⊢
  exact (integral_mono hi he.1 (fun _ => le_abs_self _)).trans he.2

end Subthree.Run
