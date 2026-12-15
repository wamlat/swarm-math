import Subthree.PivotDominationLimit

/-! The graph maximizer controls the escort score of each active colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

open Tails

lemma score_bound {V : Type} [Fintype V] [DecidableEq V] {ν : Weights V}
    {S : Finset V} {n : ℕ} {u δ r ξ : ℝ} (hn : 0 < n) (hx : 0 < ξ)
    (hs : r * (1+ξ) = n) (hr : r * ξ = u) (hl : 2*(u/n) ≤ b u δ)
    (h : Tails.Control (ν.escort (1+ξ)) S u δ) :
    |Weighted.energy ν (score ν n ξ)| ≤ 1088*(u/b u δ)^2 := by
  rw [abs_of_nonneg (Weighted.energy_nn _ _)]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he : (u/n)*(1+ξ) = ξ := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne', ← hr, ← hs]
    ring
  exact rescaled hx h hn he hl

theorem red_penalty : Penalty (R.columnWeights true) R.pwr
    (fun i => (R.x i).K.r) (fun i => (R.x i).K.x) (1/s.w) := by
  refine ⟨R.pwr_limit, fun i => (R.x i).K.rp, fun i => (R.x i).K.xp.le,
    fun i => (R.x i).K.red_exp, fun i => (R.x i).K.rx, 1088*((1/s.w)/b (1/s.w) R.δ)^2, ?_⟩
  have hu := one_div_pos.mpr s.hw
  filter_upwards [large (R.late hu)] with i hi
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.a hu x.K.hd (hd.trans_le R.redLoss.le) x.K.xp
    x.witness.top.red_support
  rw [hd] at h
  exact score_bound (Nat.zero_lt_of_lt x.K.hn) x.K.xp x.K.red_exp x.K.rx hi h

theorem blue_penalty (ha : 0 < s.u) : Penalty (R.columnWeights false) R.pwr
    (fun i => (R.x i).K.b) (fun i => (R.x i).K.y) (s.u/s.w) := by
  refine ⟨R.pwr_limit, ?_, fun i => (R.x i).K.yp.le,
    fun i => (R.x i).K.blue_exp ha, fun i => (R.x i).K.by_eq, 1088*((s.u/s.w)/b (s.u/s.w) R.δ)^2, ?_⟩
  · exact fun i => lt_of_le_of_ne (R.x i).K.bn (Ne.symm (mt (R.x i).K.bzero.mp ha.ne'))
  have hu := div_pos ha s.hw
  filter_upwards [large (R.late hu)] with i hi
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.b hu x.K.hd (hd.trans_le (R.blueLoss ha).le) x.K.yp
    (x.witness.top.blue_support ha)
  rw [hd] at h
  exact score_bound (Nat.zero_lt_of_lt x.K.hn) x.K.yp (x.K.blue_exp ha) x.K.by_eq hi h

end Subthree.Run
