import Subthree.RunQuadCone

/-! Mean square approximation by positive matrices with a single trace cap independent of both partition levels. -/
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

theorem MixedHierarchy.positive_response :
    ∃ b : ℝ, 0 < b ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U, ∀ l, ∀ hkl : k ≤ l, ∀ B : G.Charts l i, ∀ a : (G.levels l).Label,
        ConeApprox (R.columnWeights j i) (quadMatrix (G.nested hkl) B a) b ε := by
  obtain ⟨b,hb,h⟩ := quad_cone (Z := Z) j G.regular G.positive
  exact ⟨b,hb,fun k ε he => (h (G.levels k) ε he).mono fun _ hi _ hkl => hi _ (G.nested hkl)⟩

end Subthree.Run
