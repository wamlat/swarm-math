import Subthree.CoarseTriangle

/-! First mixed coefficient approximation. The bounded columns approach the actual conditional graph responses. -/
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

def responseLoss (h : H.Finer D) (B : R.CellCharts Z j y δ H i) :=
  (finiteSplit R.rowWeights H i).law.mean fun a => (R.columnWeights j i).mean fun v =>
    ‖coeffColumn h B a v - response ((finiteSplit R.rowWeights H i).part a) (B.input a)
      (R.normalized j i) v‖^2

lemma responseLoss_le (h : H.Finer D) (B : R.CellCharts Z j y δ H i) :
    responseLoss h B ≤ 2 * coeffLoss h B +
      2 * B.polarLoss (R.normalized j i) (R.columnWeights j i) := by
  apply ((finiteSplit R.rowWeights H i).law.mean_mono fun a =>
    mean_step (R.columnWeights j i) (coeffColumn h B a) (targetColumn B a)
      (response _ (B.input a) (R.normalized j i))).trans_eq
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  rfl

theorem MixedHierarchy.response_near (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      responseLoss (G.nested hkl) B < ε := by
  have hu : 0 < ε/4 := by positivity
  filter_upwards [G.coeff_small hu] with k hk
  filter_upwards [hk,G.polar_small hu] with l hl ht
  intro hkl
  filter_upwards [hl hkl,ht] with i hi hd B
  exact (responseLoss_le _ _).trans_lt (by linarith only [hi B,hd B])

end Subthree.Run
