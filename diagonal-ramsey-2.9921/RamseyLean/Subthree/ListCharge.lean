import Subthree.ListFees

/-! The bandwidth pays for all degrees up to the prescribed maximum. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

variable {L₀ : ℝ}
namespace Schedule
variable (h : Schedule n N s L₀ m)
include h

lemma weights {i : ℕ} (hi : i ≤ m) : weight (s^2) i ≤ (m.factorial:ℝ)*(s^2)^m := by
  have hs : 1 ≤ s := by linarith [h.large]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hi))
    (pow_le_pow_right₀ (one_le_pow₀ hs) hi) (by positivity) (by positivity)

lemma charge_bound (hB : 0 ≤ B) (hP : ∀ i ∈ P, i ≤ m)
    (ht : ∑ i ∈ P, (draws n μ).mean (fun w => ‖T i w‖^2) ≤ B*(n*N)/L₀) :
    charge (draws n μ) (s^2) T P ≤ m.factorial*B*(n*N/s) := by
  have hp := h.pos
  have hn := h.size
  have h₁ : s ≤ s^2 := le_self_pow₀ (by linarith [h.large]) (by decide)
  calc
    _ ≤ (m.factorial:ℝ)*(s^2)^m * (∑ i ∈ P, (draws n μ).mean (fun w => ‖T i w‖^2)) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (h.weights (hP i hi)) ((draws n μ).mean_nonneg fun _ => sq_nonneg _)
    _ ≤ (m.factorial:ℝ)*(s^2)^m * (B*(n*N)/L₀) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = m.factorial*B*(n*N/s^2) := by
      rw [h.level,scale,pow_succ]
      field_simp
      rw [pow_succ]
      ring
    _ ≤ _ := by gcongr


end Schedule

end Coupling

end Subthree.Frob
