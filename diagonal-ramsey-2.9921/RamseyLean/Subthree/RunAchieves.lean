import Subthree.RunTotalsBound

/-! Simultaneous approximation by a polynomial number of admissible masked boxes. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}

def Reading.box {H : Ramsey.Frame} (j : Bool) (M : ℝ) (z : Reading) (Q : Ramsey.Box H) :=
  Q.avg (fun w v => z.eval j M (H.colour w v) (Q.score w v))

def Achieves (R : Run P) (G : Bool → R.Scores) (j : Bool) (t M : ℝ) (Y : Reading → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ) (L : ℝ), ∀ᶠ i in U,
    ∃ D : Ramsey.Batch (R.graph G i), R.Fits G j t L a i D ∧
      ∀ z : Reading, |D.total (z.box j M) - Y z| ≤ ε

variable {Y : Reading → ℝ}

theorem Achieves.closed
    (h : ∀ ε : ℝ, 0 < ε → ∃ X, R.Achieves G j t M X ∧
      ∀ z, |X z - Y z| ≤ ε) : R.Achieves G j t M Y := by
  intro ε he
  obtain ⟨X,hx,hz⟩ := h _ (half_pos he)
  obtain ⟨a,L,hh⟩ := hx _ (half_pos he)
  refine ⟨a,L,?_⟩
  filter_upwards [hh] with i hi
  obtain ⟨D,hd,hb⟩ := hi
  refine ⟨D,hd,fun z => ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (hb z) (hz z)).trans_eq (add_halves _))

theorem Achieves.deleted (h : R.Achieves G j t M Y) (hl : Y .linear = 0) :
    R.DeletedLimit G j t M (Y .hit) (Y .mass) := by
  intro ε he
  obtain ⟨a,L,hh⟩ := h _ he
  refine ⟨a,L,?_⟩
  filter_upwards [hh] with i hi
  obtain ⟨D,hd,hb⟩ := hi
  refine ⟨D,hd,hb .hit,?_,?_⟩
  · simpa only [Ramsey.Batch.total,Reading.box,Reading.eval,Ramsey.Box.avg_one] using hb .mass
  simpa only [hl,sub_zero,Ramsey.Batch.total,Reading.box,Reading.eval,Ramsey.Box.linear,
    Ramsey.Box.avg,mul_sum,mul_left_comm M] using hb .linear

end Subthree.Run
