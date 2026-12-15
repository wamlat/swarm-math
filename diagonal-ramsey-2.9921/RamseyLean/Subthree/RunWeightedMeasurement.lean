import Subthree.RunMeasurementValues

/-! Section 30 weighted moment transfer to actual Gaussian integrals at a fixed ancestor level. -/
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

theorem MixedHierarchy.weighted_measurements (k : ℕ) (ds : List ℕ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : (G.levels l).Label → R.Row i → ℝ, (∀ a v, |w a v| ≤ 1) →
        measurementLoss (G.nested hkl) B ds w < ε := by
  filter_upwards [G.centered_transfer k ds [] he] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B w hw
  obtain ⟨A,hm,ha⟩ := B.reference_law
  rw [measurementLoss_eq _ B ds w A ha]
  exact hi B w A hw hm

end Subthree.Run
