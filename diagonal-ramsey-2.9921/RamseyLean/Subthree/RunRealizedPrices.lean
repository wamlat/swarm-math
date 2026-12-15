import Subthree.RunRectangleHit

/-! The cost and score supplied by one factor, with the two colors in the normalization of the final model. -/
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
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}


def Realizes (R : Run P) (j : Bool) (S : R.Scores) (b : ℝ) :=
  ∃ A : R.Factor j, A.Matches S ∧ A.Affords b

lemma constant_realizes (R : Run P) (j : Bool) :
    R.Realizes j (fun _ _ _ => 0) 0 :=
  ⟨_,R.constant_matches j,R.constant_affords j⟩

lemma restricted_realizes (R : Run P) (j : Bool) :
    R.Realizes j (R.overlapScore j) (-log (R.limitingDen j)) :=
  ⟨_,R.restricted_matches j,R.restricted_affords j⟩

def edgePrice (R : Run P) (j : Bool) :=
  if j then exp (-(P.a+log R.d₁)/s.w) else exp (-(P.c+s.u*log R.d₂)/s.w)

def jointPrice (R : Run P) := exp (-(log R.d₁+s.u*log R.d₂)/s.w)

lemma red_price (R : Run P) (b : ℝ) :
    tuplePrice s (-log (R.limitingDen true)) b (P.a/s.w) =
      R.edgePrice true * exp (weightPrice s false*b) := by
  rw [edgePrice,ite_eq_left rfl,← exp_add]
  unfold tuplePrice weightPrice limitingDen
  simp only [↓reduceIte]
  congr 1
  ring

lemma blue_price (R : Run P) (b : ℝ) :
    tuplePrice s b (-log (R.limitingDen false)) (P.c/s.w) =
      R.edgePrice false * exp (weightPrice s true*b) := by
  rw [edgePrice,ite_eq_right (by decide),← exp_add]
  unfold tuplePrice weightPrice limitingDen
  simp only [Bool.false_eq_true,↓reduceIte]
  congr 1
  ring

lemma joint_price (R : Run P) :
    tuplePrice s (-log R.d₁) (-log R.d₂) 0 = R.jointPrice := by
  unfold tuplePrice weightPrice jointPrice
  simp only [Bool.false_eq_true,↓reduceIte]
  congr 1
  ring

end Subthree.Run
