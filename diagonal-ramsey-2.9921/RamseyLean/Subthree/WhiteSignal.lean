import Subthree.WhiteLoss

/-! Transfer a strictly positive test to whitened rows with a uniform margin. -/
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

def smallLevel (D ε : ℝ) := (ε/(4*D))^2/D

lemma smallLevel_pos (hd : 0 < D) (he : 0 < ε) :
    0 < smallLevel D ε := by unfold smallLevel; positivity

theorem white_signal (hn : 0 < n) (hd : 0 < D) (he : 0 < ε)
    (ho : Op Z (√(D/n))) (hl : ‖Z‖^2 ≤ D*n)
    (hp : N.PosSemidef) (hb : ‖N‖ ≤ 2*D) (hs : ε < ⟪Z*Zᵀ,N⟫) :
    ε/(2*D) < ⟪(Z*whitening s₀ (smallLevel D ε))*(Z*whitening s₀ (smallLevel D ε))ᵀ,N⟫ := by
  have ht : 0 < ε/(4*D) := by positivity
  have hδ := smallLevel_pos hd he
  have hr := white_loss s₀ hn hl hδ ht
    (show smallLevel D ε*D ≤ (ε/(4*D))^2 by rw [smallLevel,div_mul_cancel₀ _ hd.ne'])
  have hu := positive_pair (white_domination s₀ (row_entries s₀ hn hd ho) (smallLevel D ε)) hp
  rw [← white_rows s₀ hδ,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left] at hu
  have hg : ⟪residue s₀ (smallLevel D ε),N⟫ ≤ n*(ε/2) :=
    ((inner_le _ _).trans (mul_le_mul hr hb (norm_nonneg _) (by positivity))).trans_eq
      (by field_simp; norm_num)
  apply lt_of_mul_lt_mul_left _ (mul_pos hd hn).le
  rw [show D*n*(ε/(2*D)) = n*(ε/2) by field_simp]
  linarith only [hu,hg,mul_lt_mul_of_pos_left hs hn]


end Localize

end Residual

end Subthree.Frob
