import Subthree.TotalPairLoss

/-! Choose a single truncation length for a linear number of projection pairs. -/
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

def height (r C D ε : ℝ) := (lossCost r C D+1)/(r/4*ε)

lemma height_pos (hr : 0 < r) (hd : 0 < D) (he : 0 < ε) (C : ℝ) :
    0 < height r C D ε := by
  unfold height lossCost
  positivity

theorem Pairs.clipped_gain (h : Pairs μ x y F G L₁ L₂ n C ε)
    (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hr : 0 < r) (he : 0 < ε) (hl : r/2*n ≤ m) (hm : (m:ℝ) ≤ r*n) :
    r/4*ε < jointTest μ x (clipped x L₁ (height r C D ε ^ 2))
      (clipped y L₂ (height r C D ε ^ 2)) := by
  have hp := height_pos hr hx.pos he C
  have hu : height r C D ε * (r/4*ε) = lossCost r C D+1 :=
    div_mul_cancel₀ _ (by positivity)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hu,h.clipped_loss hx hy hm (height r C D ε),
    mul_le_mul_of_nonneg_left (h.initial_gain hx.power he hl) hp.le]

lemma Ranges.clipped_squares (h : Ranges μ x F L₁ n C) (B : ℝ) :
    μ.avg (fun i k => squares (clipped x L₁ B) i k ^ 2) ≤ gramMoment μ x 4 := by
  refine le_trans ?_ h.squares_mean
  exact μ.avg_mono fun i k => pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
    (squares_drop (clipped_drop x L₁ B) i k) 2


end Localize

end Residual

end Subthree.Frob
