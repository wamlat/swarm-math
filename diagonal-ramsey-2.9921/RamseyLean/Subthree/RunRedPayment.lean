import Subthree.RunCliqueMiss

/-! The red history charge for every red clique when the red factor is restricted. -/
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

theorem paid_red (B : R.Factor false) (k : ℕ) :
    ∀ᶠ i in U, ∀ v : R.Tuple k i, R.clique true i v →
      0 < (R.restrictedFactor true).mass i v → 0 < B.mass i v →
      Paid (R.restrictedFactor true) B (P.a/s.w) i v (R.remaining true i v) := by
  filter_upwards [(R.restrictedFactor true).together_nn k,B.together_nn k] with i ha hb v hv hz hm
  let x := R.x i
  have hh := x.history_budget (ha v) (hb v) hz hm (red_walk hv)
    (revise_neighbors x.witness.top.left _ _ (product_miss (j := true) i v))
    (revise_allowed x.witness.top.right _ _)
  have he : Scale.historyPrice P k 0 = k*(P.a/s.w) := by
    rw [Scale.historyPrice,Nat.cast_zero,mul_zero,add_zero]
    ring
  simp only [he,fun w => survives_red ((R.x i).in_domains w) (R.x i).C (R.vertices i v)] at hh
  exact hh

end Subthree.Run
