import Subthree.WitnessPivots

/-! The normalized weight has unit mean on every retained row, and both the weight and edge entropy remain controlled observations. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


abbrev Ready (i : ℕ) :=
  R.Selected d.j d.t d.F (R.deletedPrice d.j d.t) d.ξ d.M d.exponent i
    (d.masks i) (d.initial i) (d.σ i) (d.ρ i) (d.γ i)

lemma ready : ∀ᶠ i in U, d.Ready i := d.chosen

lemma regular (h : d.Ready i) : Ent.RegularLaw (d.ρ i) (d.obs i) (R.pwr i) := h.law

lemma high (h : d.Ready i) (u : R.Row i) (hu : 0 < (d.σ i).mass u) : d.ξ ≤ d.mass i u :=
  h.rows.2.1 u hu

lemma mass_w (h : d.Ready i) (v u : R.Row i) (hu : 0 < (d.σ i).mass u) :
    d.mass i u * d.w i v u = d.K i u v := by
  have hm := d.high h u hu
  rw [w,multiplier,max_eq_right hm,← mul_assoc,
    mul_inv_cancel₀ (d.pos.trans_le hm).ne',one_mul]

lemma w_mean (h : d.Ready i) (u : R.Row i) (hu : 0 < (d.σ i).mass u) :
    expect (d.ρ i) (d.w i) u = 1 := by
  have hm := d.high h u hu
  rw [Features.expect]
  unfold w
  rw [Weights.mean_scale,multiplier,max_eq_right hm]
  exact inv_mul_cancel₀ (d.pos.trans_le hm).ne'

lemma sees_w (h : d.Ready i) : Tracks (d.obs i) (d.σ i) (d.w i) (d.ξ^2) := by
  have hb : Block (d.obs i) (view (d.initial i) (edge (d.K i))) :=
    edge_block (π₀ := d.initial i) (γ₀ := d.γ i) (P := d.K i) (H := d.H i)
  exact hb.change h.rows.1 d.pos d.small.le (f := d.multiplier i) fun u =>
    (abs_of_nonneg (d.multiplier_range i u).1).trans_le (d.multiplier_range i u).2

lemma sees_log (h : d.Ready i) : Tracks (d.obs i) (d.σ i) (edgeLog (d.K i)) (d.ξ^2) := by
  have hb : Block (d.obs i) (view (d.initial i) (edgeLog (d.K i))) :=
    log_block (π₀ := d.initial i) (γ₀ := d.γ i) (P := d.K i) (H := d.H i)
  exact hb.restrict h.rows.1 d.pos d.small.le

lemma sees_H (i : ℕ) (l : Bool) : Tracks (d.obs i) (d.γ i l) (d.H i l) 1 := by
  have hb : Block (d.obs i) (view (d.γ i l) (d.H i l)) :=
    col_block (π₀ := d.initial i) (γ₀ := d.γ i) (P := d.K i) (H := d.H i) l
  exact hb.tracks


end DeletionWitness

end Subthree.Run
