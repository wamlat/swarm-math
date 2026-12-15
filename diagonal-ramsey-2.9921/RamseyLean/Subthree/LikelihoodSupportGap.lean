import Subthree.RunScoreSupport

/-! The amount by which a candidate mean and quadratic response exceed a Gaussian selection inequality. -/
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

def gaussianMean (f : ScalarTest) (v : Vec J) (T : Matrix I I ℝ) :=
  ∫ w, standardTest f v T w ∂stdLaw (I ⊕ J)

def supportGap (d : ℝ) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ)
    (v : Vec J) (T : Matrix I I ℝ) :=
  max 0 (x (‖v‖^2) (powerTrace T) + gaussianMean f v T -
    d⁻¹ * gaussianMean (fun s τ u => max 0 (f s τ u)) v T)

lemma supportGap_nn (d : ℝ) (f : ScalarTest) (x : ℝ → (ℕ → ℝ) → ℝ)
    (v : Vec J) (T : Matrix I I ℝ) :
    0 ≤ supportGap d f x v T := le_max_left _ _

end Chaos

end Subthree.Frob.Residual.Retain
