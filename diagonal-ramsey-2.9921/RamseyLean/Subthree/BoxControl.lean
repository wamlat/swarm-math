import Subthree.IntegerBox

/-! Once the three scale tables are known, the row entries, the
moduli and all interpolation and rounding errors are automatic. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Curve

namespace Box

open Tables
variable {B : Box} {G : Grid} {L : Logs} {X : Cell} {n k : ℕ}
  {p : Form} {s : ℕ} {rev : Bool}

namespace Certified
variable (h : B.Certified G L n)
include h

lemma good (hk : k ≤ n) : Good (frequency G.s G.h k) (G.term B.slice.m L.m k) B.slice.m := by
  have he : (frequency G.s G.h k).z = G.axis k := frequency_eq h.grid.s_bound _ _
  constructor
  · rw [he]
    have ht := h.grid.re_mem k
    exact ⟨le_trans (by norm_num) ht.1,ht.2.trans_lt (by norm_num)⟩
  · exact h.middle.1
  rw [he]
  exact h.middle.approx h.grid hk

theorem factor (hx : B.Matches X) (hk : k ≤ n) :
    X.factor (G.axis k) ≤ val (B.allowance G L k) := by
  have he := Slice.allowance_ok (h.represent hx) (h.good hk) hx.leftB hx.rightB
  rw [hx.fixed,frequency_eq h.grid.s_bound] at he
  exact he

theorem control (hx : B.Matches X) :
    Patch.Control G X n ((B.patch L).cap G) (B.allowance G L) :=
  (h.fits hx).control (fun _ => h.factor hx)
    (fun _ _ => Slice.allowance_le _ _ _ _ _ _)

theorem ready (hx : B.Matches X) (hp : G.Matches p s rev) :
    Packed.Ready p s n rev X (B.block G L rev n) :=
  (h.fits hx).ready (h.control hx) hp

end Certified

theorem cover {C : Box} {H : Grid} {J : Logs} {Y : Cell} {N m : ℕ}
    (hn : 0 < n) (hl : n ≤ N)
    (hp : G.Matches p s false) (hq : H.Matches p s true)
    (hx : B.Matches X) (hy : C.Matches Y)
    (hb : B.Certified G L n) (hc : C.Certified H J n)
    (ht : Packed.check s n m (B.block G L false n) (C.block H J true n) = true) :
    Packed.Cover p s N m X Y :=
  .leaf ⟨n,_,_,hn,hl,hb.ready hx hp,hc.ready hy hq,ht⟩

end Box

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
