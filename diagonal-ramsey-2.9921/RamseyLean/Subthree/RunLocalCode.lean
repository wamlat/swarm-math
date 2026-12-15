import Subthree.RunStableTest

/-! A position from an early prefix can be tested by the full neighbourhood read from two finite codes in a later prefix. -/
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
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

def atMark (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t) (f : Mark t → ℝ) :
    R.Positions (Pos B q) :=
  fun i l w v => f (profile B t i (w,v) (embed B h i l))

def atStage (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t)
    (f : Mark t → ℝ) (r : ℕ) : R.Positions (Pos B q) :=
  fun i l w v =>
    let T := lists B t true
    let S := lists B t false
    let a := embed B h i l
    f (markOf B t i (readGroup (T.larger S i) r a (T.labelAt S r i (w,v) a)))

lemma stage_position (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t)
    {f : Mark t → ℝ} {C : ℝ} (hc : 0 < C) (hf : ∀ z, |f z| ≤ C) (r : ℕ) :
    R.PositionTest (lists B q true) (lists B q false) (atStage B h f r) := by
  let T := lists B t true
  let S := lists B t false
  let u := fun i (w : R.Row i) (l : Pos B q i) =>
    encodeRow (T.larger S i) r (embed B h i l) (T.f i w)
  let v := fun i (w : R.Row i) (l : Pos B q i) =>
    encodeRow (T.larger S i) r (embed B h i l) (S.f i w)
  let φ := fun i (w : R.Row i) (l : Pos B q i) (z : Code r) =>
    f (markOf B t i (readGroup (T.larger S i) r (embed B h i l) (u i w l,z)))
  exact position_pattern _ _ v φ hc (fun _ _ _ _ => hf _)

end Subthree.Run
