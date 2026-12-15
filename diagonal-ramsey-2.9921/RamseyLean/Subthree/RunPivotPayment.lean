import Subthree.PivotUpperPrices

/-! The finite payment inequality implies the desired exponential price on each successful tuple. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Row i → ℝ}

def keptMass (R : Run P) (i : ℕ) := (R.x i).witness.top.μ.kept (R.x i).retained

def Paid (A : R.Factor true) (B : R.Factor false) (t : ℝ) (i : ℕ)
    (v : R.Tuple k i) (J : R.Row i → ℝ) :=
  R.keptMass i * (R.rowWeights i).mean (payment A B i v J) ≤
    exp (A.charge i v + B.charge i v - k * t)

def tuplePrice (s : Setting) (b c t : ℝ) :=
  exp (weightPrice s true * b + weightPrice s false * c - t)

lemma paid_bound {t : ℝ} (ha : A.Success S b v) (hb : B.Success T c v)
    (hp : ∀ᶠ i in U, Paid A B t i (v i) (J i)) :
    AtMost (fun i => (R.rowWeights i).mean (payment A B i (v i) (J i))) (tuplePrice s b c t ^ k) :=
  (ha.charge.price hb.charge t).remove_weight (z := R.keptMass)
    (R.retained_limit.mono_left Nat.hyperfilter_le_atTop) hp

end Subthree.Run
