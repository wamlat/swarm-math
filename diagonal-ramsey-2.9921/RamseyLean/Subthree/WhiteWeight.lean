import Subthree.DetectionKernel

/-! Normalize each retained covariance direction and set the other directions to zero. -/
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

def multiplier (δ t : ℝ) := if δ < t then 1/√t else 0

lemma multiplier_size (hd : 0 < δ) (t : ℝ) : |multiplier δ t| ≤ 1/√δ := by
  unfold multiplier
  split
  · next ht =>
    rw [abs_of_pos (by have := hd.trans ht; positivity)]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ht.le)
  rw [abs_zero]
  positivity

lemma multiplier_square (hd : 0 < δ) (t : ℝ) :
    (multiplier δ t)^2*t = sharp δ t := by
  unfold multiplier sharp
  split
  · next ht =>
    have hp := hd.trans ht
    rw [div_pow,Real.sq_sqrt hp.le,one_pow,one_div,inv_mul_cancel₀ hp.ne']
  simp

lemma multiplier_proj (δ t : ℝ) : multiplier δ t * sharp δ t = multiplier δ t := by
  unfold multiplier sharp
  split <;> simp

structure Isotropic (Z : Matrix W I ℝ) (n : ℝ) (P : Matrix I I ℝ) : Prop where
  proj : IsProj P
  gram : n • (Zᵀ*Z) = P
  range : Z*P = Z

lemma Isotropic.op (h : Isotropic Z n P) (hn : 0 < n) : Op Z (√(1/n)) := by
  apply Op.of_gram (by positivity)
  apply Op.unscale hn
  rw [h.gram]
  exact h.proj.bound


end Localize

end Residual

end Subthree.Frob
