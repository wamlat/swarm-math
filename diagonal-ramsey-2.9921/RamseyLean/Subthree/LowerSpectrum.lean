import Subthree.LowerBlock

/-! Uniformly bound the total low singular mass across all fitted blocks and all eigenbases. -/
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

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

variable {κ ζ : ℝ}

variable [DecidableEq I] [DecidableEq J] {N₀ : ℝ}
variable {f : Fitted μ x J l r D B ε H K₁ ξ}

def Fitted.Lower (f : Fitted μ x J n r D B ε H K₁ ξ) (κ τ : ℝ) :=
  ∀ s : ∀ j, Spectrum (f.matrix j) 1,
    ∑ j, sliceMass (s j) (Set.Iic (κ/n)) ≤ n^2*τ

theorem lower_spectrum (f : Fitted μ x J l r D B ε H K₁ ξ)
    (hs : LowSchedule H B a C κ (τ/r) M η u N₀)
    (hx : Prior μ x l d b a C) (hc : 0 < C) (hn : N₀ ≤ (l:ℝ))
    (hb : 0 < B) (hk : 0 < κ) (hr : 0 < r) (ht : 0 < τ)
    (hp : Polar μ x l (2*B) (noiseMoments η B) B D u) : f.Lower κ τ := by
  intro s
  apply (sum_le_sum (s := univ) fun j _ => low_block (f := f) hs hx hc hn hb hk hp j (s j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right f.detection.count (by positivity)).trans_eq
    (by field_simp)


end Localize

end Residual

end Subthree.Frob
