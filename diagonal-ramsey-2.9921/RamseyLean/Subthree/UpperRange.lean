import Subthree.PooledFourth

/-! Exclude all squared singular values above any fixed positive threshold using the same flatness test. -/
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

def flatTolerance (r D δ τ : ℝ) := (δ*τ/D)^2/r

lemma flatTolerance_pos (hr : 0 < r) (hd : 0 < D) (hδ : 0 < δ) (ht : 0 < τ) :
    0 < flatTolerance r D δ τ := by unfold flatTolerance; positivity

theorem Detection.upper [DecidableEq I] [DecidableEq J]
    (h : Detection μ x v e n r D B ε) (hi : Isotropic (analysis μ w) n P)
    (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < τ)
    (hv : ∀ j, n*gramMoment μ (v j) 4 ≤ flatTolerance r D δ τ)
    (s : ∀ j, Spectrum (regressor μ n w (v j) (e j)) 1) :
    ∑ j, upperMass (s j) δ ≤ n^2*τ := by
  have hd := h.prior.pos
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_sum]
  apply (sum_le_sum (s := univ) fun j _ => upper_by_fourth (s j) δ).trans
  apply (h.pooled_fourth hi (flatTolerance_pos hr hd hδ ht).le hv).trans_eq
  rw [flatTolerance,mul_div_cancel₀ _ hr.ne',Real.sqrt_sq (by positivity),
    div_mul_cancel₀ _ hd.ne']
  ring


end Localize

end Residual

end Subthree.Frob
