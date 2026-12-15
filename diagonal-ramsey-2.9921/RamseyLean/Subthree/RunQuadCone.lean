import Subthree.RunQuadMatrix

/-! Uniform trace cap for the actual graph coefficients over all descendants at a fixed threshold. -/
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

open Localize (whitening whitening_op)

theorem quad_cone (j : Bool) (hy : Quad.Family R.rowWeights R.pwr y) (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ D : Level R.Row, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U, ∀ H : Level R.Row, ∀ h : H.Finer D, ∀ B : R.CellCharts Z j y δ H i,
        ∀ a : H.Label, ConeApprox (R.columnWeights j i) (quadMatrix h B a) b ε := by
  obtain ⟨c,hc,h⟩ := raw_cone j hy
  let r := 1 / √δ
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r^2*c,by positivity,?_⟩
  intro D ε he
  have hu (w : D.Label) : ∀ᶠ i in U, 0 < prob R.rowWeights (D.event w) →
      ConeApprox (R.columnWeights j i) (rawMatrix j y (D.event w) i) c (ε/(r^2)^2) := by
    by_cases hp : 0 < prob R.rowWeights (D.event w)
    · exact (h _ hp _ (by positivity)).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ h' => (hp h').elim
  filter_upwards [eventually_all.mpr hu] with i hi H h B a
  by_cases hp : 0 < prob R.rowWeights (D.event (parent h a))
  · have hm := (hi _ hp).congr (whitening_op (B.quad a) hd) hr.le (coeffWeight_mem h B a)
    rw [mul_div_cancel₀ _ (by positivity : (r^2)^2 ≠ 0)] at hm
    rw [funext (quadMatrix_eq h B a)]
    exact hm
  rw [quadMatrix_off h B a hp]
  exact ConeApprox.zero _ _ (by positivity) he.le

end Subthree.Run
