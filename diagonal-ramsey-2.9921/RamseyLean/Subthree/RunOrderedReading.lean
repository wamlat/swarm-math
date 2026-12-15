import Subthree.PathMarkedChoices

/-! Read all three test statistics on ordered tuples using the same colour and mark predicate. -/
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

def JumpData.records (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (B : Set (Fin k → Prefix.Space)) (v : Bool → Point (Pair R.Row) → ℕ → ℝ)
    (z : Reading) (x : Point (Pair R.Row)) :=
  let ω := d.sample E Z x
  z.total j t M (J.model.colour ω) (J.model.score (.deleted j t) ω)
    (fun b => v b x) (J.paths.marked q B ω)

def JumpData.exactTotal (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (B : Set (Fin k → Prefix.Space)) :=
  J.records j t M q B J.jumpAt

def CountChoice.totals (C : CountChoice R E) (J : JumpData d E Z)
    (j : Bool) (t M : ℝ) (q m : ℕ) (B : Set (Fin k → Prefix.Space)) :=
  J.records j t M q B (C.lossAt q m)

lemma CountChoice.total_error (C : CountChoice R E) (J : JumpData d E Z)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q m : ℕ)
    (B : Set (Fin k → Prefix.Space)) (z : Reading) (x : Point (Pair R.Row)) :
    |C.totals J j t M q m B z x - J.exactTotal j t M q B z x| ≤
      M * (C.jumpGap J q k m j x + C.jumpGap J q k m (!j) x) :=
  z.total_distance j _ ht hm _ (fun b => C.lossAt q m b x) (fun b => J.jumpAt b x)
    (J.paths.marked_sub q B (d.sample E Z x))

end Subthree.Run
