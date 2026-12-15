import Subthree.RunLikelihoodSupport

/-! Transfer homogeneous products uniformly over all bounded tests and all Gaussian expectations on the cell spaces. -/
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

theorem MixedHierarchy.homogeneous_transfer (k : ℕ) (fs : List FactorTerm) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i, ∀ w L,
      (∀ a v, |w a v| ≤ 1) → (∀ a, B.Matches a (L a)) →
      B.weightedError (R.columnWeights j i) w L (homogeneous (G.nested hkl) B fs) < ε := by
  obtain ⟨b,hb,hg⟩ := G.support_size
  filter_upwards [G.tensor_prediction k (rowDegree fs) (linDegree fs) (matDegree fs)
    (expense_nn hb fs) he] with l hl
  intro hkl
  filter_upwards [hl hkl,hg] with i hi hu B w L hw hL
  apply hi B w _ _ hw
  intro a
  exact (hL a).models B (observable_product _ _ (fun _ => rfl)
    (quadMatrix_support (G.nested hkl) B a) (B.p_proj a).symm B.size.le (hu l B a) fs)

end Subthree.Run
