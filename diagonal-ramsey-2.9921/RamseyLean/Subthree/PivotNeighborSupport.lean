import Subthree.PivotCliqueWalk

/-! Updated seed support and the indicator of a common neighborhood. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

variable {k : ℕ} {j : Bool}

omit [Fintype V] in
lemma neighbors_iff (C : Colour V) (j : Bool) (v : Fin k → V) (Y : Finset V) (y : V)
    (hy : y ∈ Y) : y ∈ neighbors C Y j v ↔ ∀ l, C.Adj j y (v l) := by
  simp only [mem_neighbors,hy,true_and]

lemma revise_neighbors {u : ℝ} {v : Fin k → V} (ha : allowed Y u a) {f : V → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hz : 0 < a.1.mean f)
    (he : 0 < u → ∀ y l, ¬ C.Adj j y (v l) → f y = 0) :
    allowed (neighbors C Y j v) u (revise a hf hz) := by
  intro hu y hy
  by_cases h : y ∈ Y
  · have hn := mt (neighbors_iff C j v Y y h).mpr hy
    obtain ⟨l,hl⟩ := not_forall.mp hn
    exact updated_vanish hf hz y (he hu y l hl)
  exact updated_null hf hz y (ha hu y h)

def survives (C : Colour V) (j : Bool) (v : Fin k → V) (w : V) : ℝ :=
  if ∀ l, C.Adj j w (v l) then 1 else 0

omit [Fintype V] in
lemma survives_mem (C : Colour V) (j : Bool) (v : Fin k → V) (w : V) :
    0 ≤ survives C j v w ∧ survives C j v w ≤ 1 := by
  unfold survives
  split <;> simp

omit [Fintype V] in
lemma survives_red {w : V} (hw : w ∈ Y ∧ w ∈ Z) (C : Colour V) (v : Fin k → V) :
    survival (neighbors C Y true v) Z w = survives C true v w := by
  simp only [survival,survives,mem_neighbors,hw.1,hw.2,true_and,and_true]

omit [Fintype V] in
lemma survives_blue {w : V} (hw : w ∈ Y ∧ w ∈ Z) (C : Colour V) (v : Fin k → V) :
    survival Y (neighbors C Z false v) w = survives C false v w := by
  simp only [survival,survives,mem_neighbors,hw.1,hw.2,true_and]

end Subthree
