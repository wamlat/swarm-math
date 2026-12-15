import Subthree.MixedBlocks

/-! Bound the pooled fourth powers with one array of uniformly small fourth moments. -/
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

lemma Detection.pooled_fourth (h : Detection μ x v e n r D B ε)
    (hi : Isotropic (analysis μ w) n P) (hu : 0 ≤ u) (hv : ∀ j, n*gramMoment μ (v j) 4 ≤ u) :
    ∑ j, fourthSum (regressor μ n w (v j) (e j)) ≤ n^2 * (√(r*u)*D) := by
  have hn := h.prior.power
  apply (sum_le_sum (s := univ) fun j _ => regressor_fourth hi hn (v j) (e j)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
  exact (mixed_sum μ v e).trans (mul_le_mul
    (Real.sqrt_le_sqrt (small_total hn h.count hu hv))
    ((Real.sqrt_le_sqrt h.last.total_fourth).trans_eq (Real.sqrt_sq h.prior.pos.le))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable [DecidableEq I] [DecidableEq J]

def upperMass {A : Matrix J I ℝ} (s : Spectrum A 1) (δ : ℝ) :=
  ∑ i, if δ ≤ s.e i then s.e i else 0

lemma upper_by_fourth {A : Matrix J I ℝ} (s : Spectrum A 1) (δ : ℝ) :
    δ*upperMass s δ ≤ fourthSum A := by
  have he := s.col
  rw [one_smul] at he
  rw [fourthSum,← he,s.q.norm_sq,upperMass,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · next h => rw [sq]; exact mul_le_mul_of_nonneg_right h (s.en i)
  rw [mul_zero]
  exact sq_nonneg _


end Localize

end Residual

end Subthree.Frob
