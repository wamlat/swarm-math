import Subthree.TraceTriangle

/-! Trace estimate for the signed correction entering the band entropy test. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

lemma correction_trace (n : ℝ) (hτ : 0 ≤ τ) (F : Matrix I I ℝ)
    (T H : W → V → ℝ) (ν : Weights V) :
    nuclear (encode μ ν (D.correction n τ F (response μ x T) H)) ≤
      2*τ * (nuclear (encode μ ν H - encode μ ν (D.q₀ n T)) +
        nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T))) +
      nuclear (encode μ ν (fun i j => D.p₂ n F i (response μ x T j))) := by
  have he : D.correction n τ F (response μ x T) H =
      fun i j => 2*τ * (H i j - D.q n F T i j) - D.p₂ n F i (response μ x T j) := rfl
  rw [he,encode_sub,encode_smul,encode_sub]
  exact nuclear_correction _ _ _ _ (by positivity)

lemma correction_budget (hτ : 0 ≤ τ) (F : Matrix I I ℝ) (T H : W → V → ℝ)
    (ν : Weights V) {C₁ C₂ C₃ : ℝ}
    (h₁ : τ*nuclear (encode μ ν H - encode μ ν (D.q₀ n T)) ≤ C₁*n)
    (h₂ : nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ C₂*n)
    (h₃ : nuclear (encode μ ν (fun i j => D.p₂ n F i (response μ x T j))) ≤ C₃*n) :
    nuclear (encode μ ν (D.correction n τ F (response μ x T) H)) ≤
      (2*C₁ + 2*τ*C₂ + C₃)*n := by
  apply (D.correction_trace n hτ F T H ν).trans
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hτ,h₃]


end Band

end Residual

end Subthree.Frob
