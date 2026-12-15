import Subthree.RowInterpolation

/-! Use a common envelope for every fixed Gram moment of a row vector. -/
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

def Envelope (μ : Weights W) (x : W → Vec I) (G : ℕ → ℝ) :=
  ∀ p : ℕ, gramMoment μ x p ≤ G p

lemma gram_nonneg (μ : Weights W) (x : W → Vec I) (p : ℕ) :
    0 ≤ gramMoment μ x p := (power_square μ x p) ▸ sq_nonneg _

lemma Envelope.nonneg (h : Envelope μ x G) (p : ℕ) : 0 ≤ G p :=
  (gram_nonneg _ _ p).trans (h p)

lemma Envelope.mono (h : Envelope μ x G) (hh : ∀ p, G p ≤ H p) :
    Envelope μ x H := fun p => (h p).trans (hh p)

lemma Envelope.map (h : Envelope μ x G) {P : Matrix J I ℝ} (hp : Op P 1) :
    Envelope μ (fun i => P*x i) G :=
  fun p => (compressed_moments hp μ x p).trans (h p)

lemma Envelope.mean (h : Envelope μ x G) : ‖meanVec μ x‖^2 ≤ G 1 := by
  rw [mean_square]
  simpa only [gramMoment,pow_one] using h 1

lemma mixed_power (μ : Weights W) (u v : W → Vec I) (p : ℕ) :
    μ.avg (fun i j => ⟪u i,v j⟫^p) ≤ gramMoment μ u p + gramMoment μ v p := by
  have he : μ.avg (fun i j => ⟪u i,v j⟫^p) = ⟪powerMean μ u p,powerMean μ v p⟫ := by
    simp only [powerMean,meanVec,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,power_scalar,Weights.avg,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,← power_square,← power_square]
  apply (inner_le _ _).trans
  nlinarith only [sq_nonneg (‖powerMean μ u p‖-‖powerMean μ v p‖),
    sq_nonneg ‖powerMean μ u p‖,sq_nonneg ‖powerMean μ v p‖]

end Slots

end Subthree.Frob
