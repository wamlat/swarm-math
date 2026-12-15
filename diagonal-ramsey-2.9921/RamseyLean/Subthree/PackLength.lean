import Subthree.PackWitnesses

/-! Take a fixed positive fraction of the power and reserve half the budget for the initial space. -/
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

def fraction (δ C : ℝ) := δ/(2*C)

lemma fraction_pos (hd : 0 < δ) (hc : 0 < C) : 0 < fraction δ C := by
  unfold fraction
  positivity

lemma floor_length (h : 2 ≤ r*n) : (r/2)*n ≤ (⌊r*n⌋₊:ℝ) := by
  linarith only [h,Nat.lt_floor_add_one (r*n)]

lemma floor_space (hn : 0 < n) (hc : 0 < C) (hd : 0 < δ)
    {f : ℝ} (hf : f ≤ δ/2*n^2) :
    f + ⌊fraction δ C*n⌋₊*(C*n) ≤ δ*n^2 := by
  have hr := fraction_pos hd hc
  apply (add_le_add hf (mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_pos hr hn).le) (mul_pos hc hn).le)).trans_eq
  unfold fraction
  field_simp
  ring

theorem Available.many [DecidableEq I] [DecidableEq J] (ha : Available μ x y n C ε δ)
    (hn : 0 < n) (hc : 0 < C) (hd : 0 < δ)
    (hf : IsProj F) (hl : (1-F).trace ≤ δ/2*n^2) :
    ∃ (L₁ : Fin ⌊fraction δ C*n⌋₊ → Matrix I I ℝ)
      (L₂ : Fin ⌊fraction δ C*n⌋₊ → Matrix J J ℝ), Pairs μ x y F 1 L₁ L₂ n C ε := by
  refine ha.pack hn hc _ hf ⟨Matrix.transpose_one,Matrix.one_mul _⟩
    (floor_space hn hc hd hl) (floor_space hn hc hd ?_)
  rw [sub_self,Matrix.trace_zero]
  positivity


end Localize

end Residual

end Subthree.Frob
