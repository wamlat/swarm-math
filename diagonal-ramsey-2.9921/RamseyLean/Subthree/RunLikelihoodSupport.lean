import Subthree.LikelihoodWeightedError

/-! The retained quadratic dimension has the needed bound, uniformly over every level and label. -/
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

theorem MixedHierarchy.support_size :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in U, ∀ l, ∀ B : G.Charts l i, ∀ a,
      ‖B.p a‖ ≤ b * √(R.pwr i : ℝ) := by
  obtain ⟨k,c,h⟩ := G.regular
  have hc := zero_le_one.trans h.exists.choose_spec.one
  have hd := G.positive
  refine ⟨√(c/G.δ),by positivity,?_⟩
  filter_upwards [h] with i hi l B a
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ c/G.δ)]
  exact retained_mass (B.quad a) (Real.sqrt_pos.mpr B.size) hd hi.length

abbrev TrialSpace (R : Run P) (i : ℕ) := Vec (R.quadIndex i ⊕ R.Row i)

def homogeneous (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
    (fs : List FactorTerm) (a : H.Label) :=
  FactorTerm.product (R.pwr i) (linBlock h B a) (quadMatrix h B a) fs

end Subthree.Run
