import Subthree.RunRedPayment

/-! The blue history charge, including zero blue exponent. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Row i → ℝ}

theorem paid_blue (A : R.Factor true) (k : ℕ) :
    ∀ᶠ i in U, ∀ v : R.Tuple k i, R.clique false i v →
      0 < A.mass i v → 0 < (R.restrictedFactor false).mass i v →
      Paid A (R.restrictedFactor false) (P.c/s.w) i v (R.remaining false i v) := by
  filter_upwards [A.together_nn k,(R.restrictedFactor false).together_nn k] with i ha hb v hv hz hm
  let x := R.x i
  have hh := x.history_budget (ha v) (hb v) hz hm (blue_walk hv)
    (revise_allowed x.witness.top.left _ _)
    (revise_neighbors x.witness.top.right _ _ (product_miss (j := false) i v))
  have he : Scale.historyPrice P 0 k = k*(P.c/s.w) := by
    rw [Scale.historyPrice,Nat.cast_zero,mul_zero,zero_add]
    ring
  simp only [he,fun w => survives_blue ((R.x i).in_domains w) (R.x i).C (R.vertices i v)] at hh
  exact hh

end Subthree.Run
