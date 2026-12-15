import Subthree.QuadraticResponse

/-! The same trace cap works for the response of either orientation. No positivity of individual vertex masses is required. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

variable {u r : ℝ}

lemma scalar_test {a C : ℝ} (h : Weighted.Tests μ ν L a C) (ha : 0 < a) :
    Signs.Fourth μ ν L (Weighted.momentBound a C 4) := by
  intro f hf
  simpa only [Even.pow_abs (by decide : Even 4)] using Weighted.moment_of_exp ha (h f hf) 4

theorem both_responses (h : Weighted.Input μ ν L n r u η c)
    (B : ℝ) (ha : 1 ≤ A) (hd : 0 < δ) :
    ∀ᶠ m : ℝ in atTop, ∀ {W V : Type} [Fintype W] [Fintype V]
      {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {s : ℝ},
      Weighted.Input μ ν L m s u η c →
        (∀ {I : Type} [Fintype I] [DecidableEq I] {x : W → Vec I}, Quad.Fit μ x m A B →
          Near μ L ν x (Signs.jointCost u η c * A^2) δ) ∧
        (∀ {I : Type} [Fintype I] [DecidableEq I] {x : V → Vec I}, Quad.Fit ν x m A B →
          Near ν (Weighted.flip L) μ x (Signs.jointCost u η c * A^2) δ) := by
  have hr := h.tests.positive
  have hb := (from_input h).pos
  have hu : 0 ≤ Weighted.momentBound (rate u η c) (2*exp 1) 4 := by
    unfold Weighted.momentBound; positivity
  have hv : 0 ≤ Weighted.momentBound (rate u η c) (Weighted.rowBudget u η) 4 := by
    unfold Weighted.momentBound Weighted.rowBudget; positivity
  filter_upwards [response (1/c) (rowFourth u η c) B hb h.budget hu ha hd,
    response (1/c) (columnFourth u η c) B hb h.budget hv ha hd] with m g k W V _ _ μ ν L s h'
  constructor
  · intro I _ _ x hx
    exact g (input_rows h') (scalar_test (fun _ hf => h'.tests.col_exp hf) hr) hx
  intro I _ _ x hx
  exact k (input_columns h') (scalar_test (L := L) (fun _ hf => h'.tests.row_exp hf) hr) hx

end Normal
end Subthree.Ent
