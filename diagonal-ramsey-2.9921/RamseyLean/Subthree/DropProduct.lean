import Subthree.DropRows

/-! A deterministic bound for the change of one product of block kernels. -/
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

lemma weighted_product {u v t : ℝ} (ht : B^2 ≤ t) :
    B*|u*v| ≤ t*u^2 + v^2 := by
  rw [abs_mul]
  have he := sq_nonneg (B*|u| - |v|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at he
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg u),sq_nonneg v,
    mul_nonneg (sq_nonneg B) (sq_nonneg u)]

omit [Fintype W] in
lemma toll_le (x : W → Vec I) (i k : W) :
    kernel x i k ^ 2 ≤ toll x i k := by
  unfold toll endpoint
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

omit [Fintype W] in
lemma large_toll (x : W → Vec I) (i k : W) (hb : 0 ≤ B)
    (h : B ≤ ‖x i‖ ∨ B ≤ ‖x k‖) (v : ℝ) :
    B*|kernel x i k*v| ≤ toll x i k + v^2 := by
  rw [toll_eq]
  apply weighted_product
  rcases h with h|h <;> linarith only [pow_le_pow_left₀ hb h 2,sq_nonneg ‖x i‖,sq_nonneg ‖x k‖]

omit [Fintype W] in
lemma drop_product (hx : Drop x w B) (hy : Drop y y' B) (hb : 0 ≤ B) (i k : W) :
    B*|kernel x i k*kernel y i k-kernel w i k*kernel y' i k| ≤ toll x i k + toll y i k := by
  rcases hx.kernel_cases i k with he|⟨he,h⟩
  · rcases hy.kernel_cases i k with hf|⟨hf,h⟩
    · rw [he,hf,sub_self,abs_zero,mul_zero]
      exact add_nonneg ((sq_nonneg _).trans (toll_le _ _ _)) ((sq_nonneg _).trans (toll_le _ _ _))
    rw [hf,mul_zero,sub_zero,mul_comm (kernel x i k),add_comm]
    exact (large_toll y i k hb h _).trans (add_le_add le_rfl (toll_le _ _ _))
  rw [he,zero_mul,sub_zero]
  exact (large_toll x i k hb h _).trans (add_le_add le_rfl (toll_le _ _ _))


end Localize

end Residual

end Subthree.Frob
