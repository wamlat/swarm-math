import Subthree.TwoSides

/-! Executable verification of a binary subdivision, with the
orientation and integrality of every split checked along the way. -/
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

namespace Cache
open Tables

open Curve

inductive Route (G H : Grid) where
  | stop (n : ℕ) (a : Card G false) (b : Card H true)
  | left (mass : Bool) (u : ℕ) (lo hi : Route G H)
  | right (mass : Bool) (u : ℕ) (lo hi : Route G H)

namespace Route
variable {G H : Grid} (s N m : ℕ)

def test : Route G H → Box → Box → Bool
  | .stop n a b, B, C => leaf s N m B C n a b
  | .left mass u lo hi, B, C =>
    B.permit mass u && test lo (B.child mass u false) C && test hi (B.child mass u true) C
  | .right mass u lo hi, B, C =>
    C.permit mass u && test lo B (C.child mass u false) && test hi B (C.child mass u true)

variable {s N m} {p : Form} {B C : Box} {X Y : Cell}

theorem sound (hg : G.Matches p s false) (hh : H.Matches p s true)
    (hx : B.Matches X) (hy : C.Matches Y) {T : Route G H}
    (h : test s N m T B C = true) : Packed.Cover p s N m X Y := by
  induction T generalizing B C X Y with
  | stop n a b =>
    rw [test] at h
    exact leaf_ok hg hh hx hy h
  | left mass u lo hi ih il =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨a,ha⟩ := hx.split h.1.1
    apply Packed.Cover.left a
    rintro (_|_)
    · exact ih (ha false) hy h.1.2
    exact il (ha true) hy h.2
  | right mass u lo hi ih il =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨a,ha⟩ := hy.split h.1.1
    apply Packed.Cover.right a
    rintro (_|_)
    · exact ih hx (ha false) h.1.2
    exact il hx (ha true) h.2

end Route

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
