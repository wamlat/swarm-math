import Subthree.ListPairing

/-! One scale controls the list length, bandwidth and geometric parameter simultaneously. -/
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

def scale (s : ℝ) (m : ℕ) := (s^2)^(m+1)

def ratio (L : ℝ) := (L^8)⁻¹

structure Schedule (n : ℕ) (N s L : ℝ) (m : ℕ) : Prop where
  large : 2 ≤ s
  level : L = scale s m
  count : 1 ≤ (n:ℝ)
  short : n*L ≤ N
  long : N ≤ 2*n*L

variable {L₀ : ℝ}

lemma scale_limits (hs : 2 ≤ s) (m : ℕ) : s ≤ scale s m := by
  have h₁ : 1 ≤ s := by linarith
  apply le_trans (le_self_pow₀ h₁ (by decide : 2 ≠ 0))
  exact le_self_pow₀ (one_le_pow₀ h₁) (Nat.succ_ne_zero _)

theorem choose_length (hs : 2 ≤ s) (h : L₀ = scale s m) (hn : 2*L₀ ≤ N) :
    Schedule ⌊N/L₀⌋₊ N s L₀ m := by
  have hp : 0 < L₀ := by
    rw [h]
    exact lt_of_lt_of_le (by linarith : 0 < s) (scale_limits hs _)
  have hu : 2 ≤ N/L₀ := (le_div_iff₀ hp).mpr hn
  have hr := Nat.lt_floor_add_one (N/L₀)
  refine ⟨hs,h,by linarith,(le_div_iff₀ hp).mp (Nat.floor_le (by linarith)),?_⟩
  exact (div_le_iff₀ hp).mp (by linarith)

namespace Schedule
variable (h : Schedule n N s L₀ m)
include h

lemma minimum : 2 ≤ L₀ := h.large.trans ((scale_limits h.large m).trans_eq h.level.symm)

lemma length : (n:ℝ) ≤ N := by
  apply le_trans _ h.short
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith [h.minimum])

lemma square : (n:ℝ)^2 ≤ n*N/s := by
  have hs : 0 < s := by linarith [h.large]
  have ht : s ≤ L₀ := (scale_limits h.large m).trans_eq h.level.symm
  have h₁ := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)).trans h.short
  rw [le_div_iff₀ hs,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)

end Schedule


end Coupling

end Subthree.Frob
