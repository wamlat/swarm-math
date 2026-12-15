import Subthree.PivotDomination

/-! Section 25. Every projection on either colour has a common exponential bound under any fixed bounded density change. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Weighted
variable (j : Bool)

def cellRate := Pivot.exponent (s.price j) R.δ R.c
def cellBound := Pivot.limit (s.price j) R.δ

lemma cellRate_pos : 0 < R.cellRate j := by
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  have := hi.tests.positive
  have := R.hc
  unfold cellRate Pivot.exponent
  positivity

lemma cellBound_pos : 0 < R.cellBound j := by
  unfold cellBound Pivot.limit Pivot.base
  positivity

theorem cell_bound (D : ℝ) :
    ∀ᶠ i in atTop, ∀ (E : Projector R.Row) (σ : Weights (R.Row i)),
      Ent.Density σ (R.rowWeights i) D →
      σ.avg (fun v w => exp (R.cellRate j * |Tensor.kernel (R.pieceVectors E j i) v w|)) ≤
        R.cellBound j := by
  have hlim : Tendsto (fun i => (R.x i).factor j) atTop atTop := by
    apply tendsto_atTop_mono' _ _ R.real_grows
    exact R.inputs.mono fun i hi => (hi j).low
  obtain ⟨i,hi⟩ := (R.matrix_input j).exists
  have h := Pivot.uniform_abs hi.tests.const R.hc hi.tests.positive D
  filter_upwards [R.inputs,hlim.eventually h] with m hm hs
  intro E σ hd
  exact hs (hm j) hd (Residual.kernel_positive _) (R.piece_order E j m)

end Subthree.Run
