import Subthree.RunScalarLossBounds

/-! Weighted transfer of every bounded continuous transform of a fixed measurement polynomial, in averaged absolute error. -/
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

theorem MixedHierarchy.bounded_transfer (k : ℕ) (hf : Poly f) (hφ : BoundedTest φ)
    (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : (G.levels l).Label → R.Row i → ℝ, (∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) →
        scalarLoss (G.nested hkl) B (transform φ f) w < ε := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hu⟩ := dominates_poly R hf hφ hd
  obtain ⟨g',hg',hv⟩ := dominates_poly R hf (negative_test hφ) hd
  filter_upwards [G.scalar_transfer k hg hd,G.scalar_transfer k hg' hd] with l ha hb
  intro hkl
  filter_upwards [ha hkl,hb hkl] with i hi hj B w hw
  have hh (a x) : |w a x| ≤ 1 := (abs_of_nonneg (hw a x).1).trans_le (hw a x).2
  apply (scalarLoss_sandwich _ B hd.le hu hv hw).trans_lt
  linarith only [hi B w hh,hj B w hh]

theorem MixedHierarchy.compare : G.Comparison := by
  intro k n t φ hφ ε he
  filter_upwards [G.bounded_transfer k (Poly.truncated t n) hφ he] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B w hw
  exact (reference_difference _ B t n φ w).trans (hi B (fun _ => w) (fun _ => hw)).le

end Subthree.Run
