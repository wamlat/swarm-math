import Subthree.LikelihoodUpperApprox

/-! Weighted comparison for positive parts of arbitrary polynomial scores. -/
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

theorem dominates_approx (R : Run P) (hf : Approaches (2*(2/R.c)) f)
    (hi : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (v : Vec J) (T : Matrix I I ℝ),
      ‖v‖ ≤ 2*(2/R.c) → ‖T‖ ≤ 2*(2/R.c) → Tᵀ = T →
        Integrable (standardTest f v T) (stdLaw (I ⊕ J)))
    (he : 0 < ε) : ∃ g, Poly g ∧ R.Dominates f g ε := by
  have hc : 0 < 2/R.c := by have := R.hc; positivity
  obtain ⟨g,hg,h₁,h₂⟩ := hf.majorant (by positivity) hi he
  refine ⟨g,hg,?_⟩
  intro D H i j Z y δ h B a v
  have ht := block_sizes h B a v
  refine ⟨fun x => h₁ _ _ (measured h B a v x) (cell_box h B a v),?_⟩
  rw [normalValue_eq,normalValue_eq]
  exact h₂ _ _ (ht.1.trans (by linarith)) ht.2 (quadMatrix_symm h B a v)

theorem MixedHierarchy.positive_transfer (k : ℕ) (hf : Poly f)
    (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : (G.levels l).Label → R.Row i → ℝ, (∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) →
        scalarLoss (G.nested hkl) B (transform (max 0) f) w < ε := by
  have hd : 0 < ε/3 := by positivity
  have hL : 0 ≤ 2*(2/R.c) := by have := R.hc; positivity
  have hA := hf.positive_approx hL
  have hi {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (v : Vec J) (T : Matrix I I ℝ) (hv : ‖v‖ ≤ 2*(2/R.c)) (ht : ‖T‖ ≤ 2*(2/R.c))
      (hs : Tᵀ = T) :
      Integrable (standardTest (transform (max 0) f) v T) (stdLaw (I ⊕ J)) :=
    (integrable_zero _ ℝ _).sup (hf.standard_integrable hL hv ht hs)
  obtain ⟨g,hg,hu⟩ := dominates_approx R hA hi hd
  obtain ⟨g',hg',hv⟩ := dominates_approx R hA.neg
    (fun v T hv ht hs => (hi v T hv ht hs).neg) hd
  filter_upwards [G.scalar_transfer k hg hd,G.scalar_transfer k hg' hd] with l ha hb
  intro hkl
  filter_upwards [ha hkl,hb hkl] with i hi hj B w hw
  have hh (a x) : |w a x| ≤ 1 := (abs_of_nonneg (hw a x).1).trans_le (hw a x).2
  apply (scalarLoss_sandwich _ B hd.le hu hv hw).trans_lt
  linarith only [hi B w hh,hj B w hh]

end Subthree.Run
