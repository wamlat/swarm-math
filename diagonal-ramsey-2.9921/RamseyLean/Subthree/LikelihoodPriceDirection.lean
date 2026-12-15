import Subthree.RunCappedTrials

/-! Use the gradient of a finite partial sum of the logarithmic price. The direction uses only fixed Gaussian readings. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}

def priceWeight (t : ℝ) (r : ℕ) := t^(r+2)/2

def priceSlope (t : ℝ) (p : ℕ) (a : ℝ) :=
  ∑ r ∈ range p, priceWeight t r * a^(r+1)

def priceTest (t : ℝ) (p : ℕ) (c : ℝ) : ScalarTest := fun _ _ u =>
  (c + t^2 * u 0) + ∑ r ∈ range p, priceWeight t r * (-u (r+1))

def priceTarget (t : ℝ) (p : ℕ) (s : ℝ) (τ : ℕ → ℝ) :=
  t^2 * s + ∑ r ∈ range p, priceWeight t r * τ (r+1)

def priceParameter (t : ℝ) (p : ℕ) (z : Parameters) :=
  t^2 * z none + ∑ r ∈ range p, priceWeight t r * z (some r)

lemma priceParameter_continuous (t : ℝ) (p : ℕ) : Continuous (priceParameter t p) := by
  unfold priceParameter
  fun_prop

lemma priceTest_poly (t : ℝ) (p : ℕ) (c : ℝ) : Poly (priceTest t p c) := by
  have hu (r : ℕ) : Poly (fun _ _ u => -u (r+1)) := by
    simpa only [zero_sub] using (Poly.fixed 0).sub (Poly.obs (r+1))
  exact ((Poly.fixed c).add ((Poly.fixed (t^2)).mul (Poly.obs 0))).add
    (Poly.sum (range p) (F := fun r _ _ u => priceWeight t r * (-u (r+1)))
      (fun r _ => (Poly.fixed _).mul (hu r)))

def Sample.priceGap (d t : ℝ) (p : ℕ) (c : ℝ) :=
  X.gap d (priceTest t p c) (priceTarget t p)

lemma Sample.priceGap_eq (d t : ℝ) (p : ℕ) (c : ℝ) :
    X.priceGap d t p c = max 0 (priceParameter t p X.params +
      X.expect (priceTest t p c) - d⁻¹ * X.expect (fun s τ u => max 0 (priceTest t p c s τ u))) :=
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
