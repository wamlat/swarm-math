import Subthree.RowSlack

/-! Reduce the independent comparisons to finite real sums on the
closed segments. All truncation, sampling and final rounding losses
are accounted for by the proved implications. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel Arithmetic

def GridFloor (r q : Range) (p : Form) (h : ℝ) (N m : ℕ) :=
  ∀ d e : Data, Segment r d.a d.b d.c → Segment q e.a e.b e.c →
    (Arithmetic.unit m).v ≤ discrete p d e h N

structure GridBounds : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, GridFloor (wide w.band) (narrow w.band) (pairForm w h)
    pairStep 359 w.intermediate
  single : ∀ w, ∀ h : w ∈ solo, GridFloor unitRange nullRange (soloForm w h)
    soloStep 1599 w.intermediate

lemma GridFloor.floor {r q : Range} {p : Form} {h : ℝ} {N m : ℕ} {z V : ℝ}
    (g : GridFloor r q p h N m) (hr : r.C ≤ 1) (hq : q.C ≤ 1)
    (hl : r.L ≤ r.W) (hk : q.L ≤ q.W) (hh : h ∈ Ioc (0:ℝ) 1) (hn : 0 < N)
    (hv : q.W ≤ V) (hw : z < exp p.offset * (Arithmetic.unit m).v - surcharge p r.W V h) :
    Floor r q (objective p 0) z := by
  intro a b c hc x y w hd
  have he := g ⟨a,b,c⟩ ⟨x,y,w⟩ hc hd
  apply hw.trans_le
  have hf := fits_segment hq hk hd
  have hv : Data.Fits ⟨x,y,w⟩ V := ⟨hf.ha,hf.hb,hf.hc,hf.le.trans hv⟩
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left he (exp_pos _).le) _).trans
    (grid_lower p (fits_segment hr hl hc) hv hh hn)

lemma GridBounds.reduced (g : GridBounds) : ReducedBounds := by
  constructor
  · intro w h
    exact (g.pair w h).floor le_rfl (cap_high w.band)
      (by cases w.band <;> norm_num [wide,Band.L])
      (by cases w.band <;> norm_num [narrow,Band.L,Band.U])
      pair_mem (by decide) (V := 5)
      (by cases w.band <;> norm_num [narrow,Band.U]) (pair_slack w h)
  intro w h
  exact (g.single w h).floor le_rfl zero_le_one zero_le_one le_rfl solo_mem
    (by decide) (V := 0) le_rfl (solo_slack w h)


end Sampling

end Subthree.Marginal.Extreme

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_discrete (grids : Sampling.GridBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_segments grids.reduced build represent uses

end Subthree
