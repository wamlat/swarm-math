import Subthree.ScaledCovariance

/-! Bound the removed covariance in Frobenius norm by its trace times the spectral threshold. -/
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

variable [DecidableEq W] [DecidableEq I] (s₀ : Spectrum Z n)

def residue (δ : ℝ) :=
  s₀.p.mat fun i => if δ < s₀.d i then 0 else s₀.d i

lemma white_loss (hn : 0 < n) (hl : ‖Z‖^2 ≤ D*n)
    (hd : 0 < δ) (ht : 0 < τ) (he : δ*D ≤ τ^2) :
    ‖residue s₀ δ‖ ≤ τ*n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [residue,s₀.p.norm_sq,mul_pow]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he (sq_nonneg n)))
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_mass s₀ hn hl) hd.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg hd.le (s₀.dn i)
  · next h => rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (s₀.dn i)

lemma white_domination (he : ∀ i, s₀.d i ≤ D) (δ : ℝ) :
    (D • s₀.E δ + residue s₀ δ - n • (Z*Zᵀ)).PosSemidef := by
  rw [← s₀.row,Spectrum.E,residue,← s₀.p.smul,← s₀.p.add,← s₀.p.sub]
  apply axes_positive
  intro i
  unfold sharp
  split
  · simpa using he i
  · simp


end Localize

end Residual

end Subthree.Frob
