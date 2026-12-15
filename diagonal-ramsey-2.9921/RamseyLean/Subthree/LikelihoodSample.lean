import Subthree.LikelihoodSupportGap

/-! Package a Gaussian reference, including finite orthogonal coordinates, so limits may range over changing dimensions. -/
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

structure Sample where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [di : DecidableEq I]
  v : Vec J
  q : Axes I
  a : I → ℝ

attribute [instance] Sample.fi Sample.fj Sample.di

def Sample.matrix (X : Sample) := X.q.mat X.a

lemma Sample.symm (X : Sample) : X.matrixᵀ = X.matrix := X.q.symm X.a

def sampleOf (v : Vec J) (T : Matrix I I ℝ) (ht : Tᵀ = T) : Sample :=
  ⟨I,J,v,(axes T ht).choose,(axes T ht).choose_spec.choose⟩

lemma sampleOf_T (v : Vec J) (T : Matrix I I ℝ) (ht : Tᵀ = T) :
    (sampleOf v T ht).matrix = T :=
  (axes T ht).choose_spec.choose_spec

def Sample.gap (X : Sample) (d : ℝ) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ) :=
  supportGap d f x X.v X.matrix

lemma sampleOf_gap (v : Vec J) (T : Matrix I I ℝ) (ht : Tᵀ = T)
    (d : ℝ) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ) :
    (sampleOf v T ht).gap d f x = supportGap d f x v T := by
  rw [Sample.gap,sampleOf_T]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
