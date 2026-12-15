import Subthree.CompressionLoss

/-! Restrict the whitened rows to a covariance projection with bounded regression and large trace. -/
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

def fitLevel (D ε : ℝ) := (2*D)^2/(ε/(4*D))

lemma fitLevel_pos (hd : 0 < D) (he : 0 < ε) : 0 < fitLevel D ε := by
  unfold fitLevel
  positivity

theorem Isotropic.fit_cut (h : Isotropic Z n P) (hn : 0 < n) (hd : 0 < D) (he : 0 < ε)
    (hb : ‖N‖ ≤ 2*D) (hs : ε/(2*D) < ⟪Z*Zᵀ,N⟫) :
    ∃ F, Isotropic (Z*F) n F ∧ Op (fit n (Z*F) N) (fitLevel D ε) ∧
      n^2*(ε/(4*D)) < (fit n (Z*F) N).trace := by
  have hk := fitLevel_pos hd he
  obtain ⟨F,hf,hp,ho,ht⟩ := compress_fit h.proj (h.fit_support N) hk
  refine ⟨F,h.restrict hf hp,by rw [fit_project n Z N hf]; exact ho,?_⟩
  have hl : (fit n Z N).trace - (F*fit n Z N*F).trace ≤ n^2*(ε/(4*D)) := by
    apply le_of_mul_le_mul_left _ hk
    apply (ht.trans (pow_le_pow_left₀ (norm_nonneg _) (h.fit_size hn hb) 2)).trans_eq
    unfold fitLevel
    field_simp
  have hg : n^2*(ε/(2*D)) < (fit n Z N).trace := by
    rw [fit_trace]
    exact mul_lt_mul_of_pos_left hs (sq_pos_of_pos hn)
  rw [fit_project n Z N hf]
  rw [show ε/(2*D) = 2*(ε/(4*D)) by field_simp; ring] at hg
  linarith only [hl,hg]


end Localize

end Residual

end Subthree.Frob
