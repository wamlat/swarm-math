import Subthree.UpperRange

/-! Collect the fitted observations and quantify the upper bound over all choices of eigenbases. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

structure Fitted (μ : Weights W) (x : W → Vec I) (J : Type) [Fintype J]
    (n r D B ε H K₁ ξ : ℝ) where
  m : ℕ
  v : Fin m → W → Vec I
  e : Fin m → W → Vec J
  w : W → Vec I
  P : Matrix I I ℝ
  detection : Detection μ x v e n r D B ε
  regression : Regression μ x w P (observation μ v e) n H K₁ ξ

namespace Fitted
variable (f : Fitted μ x J n r D B ε H K₁ ξ)

def matrix (j : Fin f.m) := regressor μ n f.w (f.v j) (f.e j)

lemma total : n^2*ξ < ∑ j, ‖f.matrix j‖^2 := by
  simpa only [fit_total,matrix] using f.regression.gain

lemma bounded : Op (∑ j, (f.matrix j)ᵀ*f.matrix j) K₁ := by
  unfold matrix
  rw [← fit_sum]
  exact f.regression.op

variable [DecidableEq I] [DecidableEq J]

def Upper (δ τ : ℝ) :=
  ∀ s : ∀ j, Spectrum (f.matrix j) 1, ∑ j, upperMass (s j) δ ≤ n^2*τ

theorem upper_of_flat (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < τ)
    (hv : ∀ j, n*gramMoment μ (f.v j) 4 ≤ flatTolerance r D δ τ) : f.Upper δ τ :=
  fun s => f.detection.upper f.regression.iso hr hδ ht hv s

end Fitted


end Localize

end Residual

end Subthree.Frob
