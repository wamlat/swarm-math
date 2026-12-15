import Subthree.FactorCodes

/-! A box stores its two endpoint mass pairs and its two endpoint
scales. It also uses the logarithms at the midpoint scale. -/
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

structure Logs where
  l : ℕ
  r : ℕ
  m : ℕ

structure Box where
  a : ℕ
  b : ℕ
  a' : ℕ
  b' : ℕ
  c : ℕ
  d : ℕ
  fixed : Bool

namespace Box
variable (B : Box) (G : Grid) (L : Logs)

def slice : Slice := ⟨B.c,B.d,(B.c+B.d)/2⟩

def patch : Patch :=
  ⟨fun i => if i then B.a' else B.a,fun i => if i then B.b' else B.b,
    fun j => if j then B.d else B.c,fun j => if j then L.r else L.l⟩

def allowance (k : ℕ) :=
  B.slice.allowance (frequency G.s G.h k) (G.term B.slice.m L.m k) B.b B.b' B.fixed

def block (rev : Bool) (n : ℕ) :=
  (B.patch L).block G rev n ((B.patch L).cap G) (B.allowance G L)

structure Matches (X : Cell) : Prop where
  leftA : X.a = val B.a
  leftB : X.b = val B.b
  rightA : X.a' = val B.a'
  rightB : X.b' = val B.b'
  left : X.scale.c = val B.c
  right : X.scale.d = val B.d
  fixed : X.fixed = B.fixed

structure Certified (n : ℕ) : Prop where
  grid : G.Valid n
  mesh : G.h ≤ 150
  left : G.Bounded B.a B.b
  right : G.Bounded B.a' B.b'
  exactMid : B.c+B.d = 2*B.slice.m
  start : G.Known n B.c L.l
  finish : G.Known n B.d L.r
  middle : G.Known n B.slice.m L.m

variable {B G L} {X : Cell} {n k : ℕ}

lemma Certified.shrink (h : B.Certified G L n) (hk : k ≤ n) : B.Certified G L k :=
  ⟨h.grid.shrink hk,h.mesh,h.left,h.right,h.exactMid,h.start.shrink hk,
    h.finish.shrink hk,h.middle.shrink hk⟩

lemma Certified.represent (h : B.Certified G L n) (hx : B.Matches X) :
    B.slice.Represents X.scale := by
  refine ⟨hx.left,hx.right,?_⟩
  rw [Span.mid,hx.left,hx.right,← val_add,h.exactMid,val_scale,Nat.cast_ofNat]
  ring

lemma Certified.fits (h : B.Certified G L n) (hx : B.Matches X) :
    (B.patch L).Fits G X n := by
  refine ⟨h.grid,h.mesh,?_,?_,?_⟩
  · rintro (_|_)
    · exact h.left
    exact h.right
  · rintro (_|_)
    · exact h.start
    exact h.finish
  rintro (_|_) (_|_) <;> simp [Cell.vertex,Cell.point,patch,edge,blend_start,blend_finish,
    hx.leftA,hx.leftB,hx.rightA,hx.rightB,hx.left,hx.right]

end Box

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
