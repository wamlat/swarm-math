import Subthree.GuessTests

/-! Maximize the energy of the predictable part less the information cost. A known test lower bounds the gain of every refinement. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q p : W → G}

lemma gain_test (μ : Weights W) (q : W → G) (hw : Refines w z) (hp : Known w p) :
    μ.mean (fun i => 2*⟪p i,noise μ z q i⟫ - ‖p i‖^2) ≤ energy μ q w - energy μ q z := by
  have h (i : W) : 2*⟪p i,guess μ w q i - guess μ z q i⟫ - ‖p i‖^2 ≤
      ‖guess μ w q i - guess μ z q i‖^2 := by
    have hi := sq_nonneg ‖p i - (guess μ w q i - guess μ z q i)‖
    rw [norm_sub_sq_real] at hi
    linarith only [hi]
  have hh := μ.mean_mono h
  rw [gain μ q hw] at hh
  simp only [noise,inner_sub_right,Weights.mean_sub,Weights.mean_scale,test_guess μ w hp] at hh ⊢
  exact hh

def Best (μ : Weights W) (q : W → G) (a : ℝ) (z : W → W) :=
  ∀ w : W → W, a * energy μ q w - info μ w ≤ a * energy μ q z - info μ z

lemma best (μ : Weights W) (q : W → G) (a : ℝ) : ∃ z, Best μ q a z := by
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun w => a * energy μ q w - info μ w)
    (show (univ : Finset (W → W)).Nonempty from ⟨id,mem_univ _⟩)
  exact ⟨z,fun w => hz w (mem_univ _)⟩

lemma Best.budget (h : Best μ q a z) (ha : 0 ≤ a) (hA : ∀ i, ‖q i‖ ≤ A) :
    info μ z ≤ a * A^2 := by
  obtain ⟨i,_⟩ := (card_pos.mp (Nat.cast_pos.mp (cells_pos μ z)))
  have ht := h (fun _ => i)
  rw [info_zero] at ht
  have h₁ : 0 ≤ energy μ q (fun _ => i) := μ.mean_nonneg fun j => sq_nonneg _
  have h₂ : energy μ q z ≤ A^2 :=
    μ.mean_le fun i => pow_le_pow_left₀ (norm_nonneg _) (length μ z hA i) 2
  linarith only [ht,mul_nonneg ha h₁,mul_le_mul_of_nonneg_left h₂ ha]


end Partition

end Quad
end Subthree.Frob
