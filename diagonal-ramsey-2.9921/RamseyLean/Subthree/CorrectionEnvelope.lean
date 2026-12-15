import Subthree.CorrectionRange

/-! Centering and trimming a block preserve moment bounds, and a zero projection gives a constant adjustment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

lemma Envelope.trim (hx : Envelope μ x G) (hp : IsProj P) :
    Envelope μ (trimmed μ P x) (devEnvelope G) :=
  hx.dev.map hp.compl.bound

def correctionEnvelope (G : ℕ → ℝ) := sumEnvelope (devEnvelope G) G

lemma Envelope.correct (hx : Envelope μ x G) (hp : IsProj P) :
    Envelope μ (adjustment μ P x) (correctionEnvelope G) :=
  (hx.trim hp).sub hx

lemma trim_centered (μ : Weights W) (x : W → Vec I) (P : Matrix I I ℝ) :
    Centered μ (trimmed μ P x) := (deviation_centered μ x).map (1-P)

lemma trim_energy (hp : IsProj P) (μ : Weights W) (x : W → Vec I) :
    energy μ (trimmed μ P x) ≤ energy μ x :=
  (contracted_energy hp.compl.bound μ _).trans (deviation_energy μ x)

lemma adjustment_zero (μ : Weights W) (x : W → Vec I) (i : W) :
    adjustment μ 0 x i = -meanVec μ x := by
  rw [adjustment_formula,Matrix.zero_mul,sub_zero]

lemma trim_delta (μ : Weights W) (x : W → Vec I) (P : Matrix I I ℝ) (i j : W) :
    trimmed μ P x i - trimmed μ P x j = (1-P)*(x i-x j) := by
  rw [trimmed,trimmed,← Matrix.mul_sub,deviation,deviation,sub_sub_sub_cancel_right]

lemma adjustment_delta (μ : Weights W) (x : W → Vec I) (P : Matrix I I ℝ) (i j : W) :
    adjustment μ P x i - adjustment μ P x j =
      -(P*deviation μ x i - P*deviation μ x j) := by
  rw [adjustment_formula,adjustment_formula]
  abel

end Slots

end Subthree.Frob
