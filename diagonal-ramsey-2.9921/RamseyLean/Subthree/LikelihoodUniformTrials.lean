import Subthree.RunTypicalPrice

/-! Uniform Gaussian approximation estimates sufficient for the regular tilt. The dimension and the number of positive modes may be arbitrary. -/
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

def UniformTrials (L t : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℝ, 0 ≤ N ∧ ∃ n : ℕ, ∀ X : Sample, X.inUnit → ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
      (∀ p ≤ m, X.trial t (n+1) (fun z => (clipped N z)^(2*p)) ≤ C p) ∧
      (∀ K : ℝ, 0 < K → X.trial t (n+1) (cappedError N K) ≤ ε) ∧
      X.trial t (n+1) (fun z => Ent.xlog (clipped N z)) ≤ X.price t + ε

def UniformGaussian := ∀ L t : ℝ, 0 ≤ L → 0 ≤ t → t < 1 → UniformTrials L t

end Chaos

end Subthree.Frob.Residual.Retain
