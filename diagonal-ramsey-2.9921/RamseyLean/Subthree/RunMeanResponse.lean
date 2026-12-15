import Subthree.MeanResponse

/-! The graph response with separate bounds on the mean square and on the maximum. -/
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

open Ent Ent.Normal
variable (R)

theorem mean_responses (j : Bool) {A δ d : ℝ} (B : ℝ) (ha : 1 ≤ A)
    (hd : 0 < d) (he : 0 < δ) :
    ∀ᶠ i in U, ∀ {I : Type} [Fintype I] [DecidableEq I] {x : R.Row i → Vec I},
      Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
      (R.rowWeights i).mean (fun w => ‖x w‖^2) ≤ d →
      Near (R.rowWeights i) ((R.x i).entries j) (R.columnWeights j i) x
        (Signs.jointCost (s.price j) R.δ R.c * d) δ := by
  obtain ⟨i,h⟩ := (R.matrix_input j).exists
  have ht : Tendsto (fun i => (R.pwr i : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp R.pwr_limit
  have hr := h.tests.positive
  have hb := (from_input h).pos
  have hu : 0 ≤ Weighted.momentBound (rate (s.price j) R.δ R.c) (2*exp 1) 4 := by
    unfold Weighted.momentBound; positivity
  filter_upwards [R.matrix_input j,ht.eventually (mean_response (1/R.c)
    (rowFourth (s.price j) R.δ R.c) B hb h.budget hu hd ha he)] with i hi g I _ _ x hx hm
  exact g (input_rows hi) (scalar_test (fun _ hf => hi.tests.col_exp hf) hr) hx hm

end Subthree.Run
