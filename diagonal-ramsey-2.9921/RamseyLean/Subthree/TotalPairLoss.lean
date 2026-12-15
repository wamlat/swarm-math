import Subthree.AverageBlocks

/-! The full weighted change is at most a fixed constant divided by the square root of the cutoff. -/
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

def lossCost (r C D : ℝ) := 2*(r*D*(1+3*C^2)) + 4*D^2

theorem Pairs.clipped_loss (h : Pairs μ x y F G L₁ L₂ n C ε)
    (hx : Bounds μ x n D) (hy : Bounds μ y n D) (hm : (m:ℝ) ≤ r*n) (H : ℝ) :
    H * jointTest μ x (blocks x L₁) (blocks y L₂) ≤
      H * jointTest μ x (clipped x L₁ (H^2)) (clipped y L₂ (H^2)) + lossCost r C D := by
  have hu := μ.avg_mono (weighted_drop (clipped_drop x L₁ (H^2))
    (clipped_drop y L₂ (H^2)) (kernel x))
  simp only [Weights.avg_add,Weights.avg_scale] at hu
  have h₁ := h.first.total_bound hx hm
  have h₂ := h.last.total_bound hy hm
  have h₃ := (h.first.squares_mean).trans hx.fourth
  have h₄ := (h.last.squares_mean).trans hy.fourth
  have h₅ := hx.fourth
  unfold gramMoment at h₅
  unfold jointTest lossCost
  linarith only [hu,h₁,h₂,h₃,h₄,h₅]

lemma Pairs.initial_gain (h : Pairs μ x y F G L₁ L₂ n C ε)
    (hn : 0 < n) (he : 0 < ε) (hm : (r/2)*n ≤ m) :
    r/2*ε ≤ jointTest μ x (blocks x L₁) (blocks y L₂) := by
  have hs := sum_le_sum (s := univ) fun j _ => (h.gain j).le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hs
  apply le_of_mul_le_mul_left _ hn
  rw [jointTest_eq,show n*(r/2*ε) = r/2*n*ε by ring]
  exact (mul_le_mul_of_nonneg_right hm he.le).trans hs


end Localize

end Residual

end Subthree.Frob
