import Subthree.KernelPair

/-! Truncate an arbitrary feature array and identify its squared Gram moment as a mixed test. -/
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

open Padded (slot)
variable {k l : ℕ}

def crop (x : W → Vec I) (B : ℝ) (i : W) := if ‖x i‖ ≤ B then x i else 0

omit [Fintype W] in
lemma crop_drop (x : W → Vec I) (B : ℝ) : Drop x (crop x B) B := by
  intro i
  unfold crop
  split
  · exact Or.inl rfl
  · next he => exact Or.inr ⟨rfl,le_of_not_ge he⟩

lemma crop_fit (hn : 0 < n) (hb : 0 ≤ B) (hh : n^2*gramMoment μ x 4 ≤ M) :
    Quad.Fit μ (crop x B) n B M := by
  refine ⟨hn,fun i => ?_,le_trans ?_ hh⟩
  · unfold crop
    split
    · assumption
    · rwa [norm_zero]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
  apply μ.avg_mono
  intro i j
  change kernel (crop x B) i j ^ 4 ≤ _
  rw [show 4 = 2*2 by rfl,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) ((crop_drop x B).kernel_sq i j) 2

lemma crop_pair (μ : Weights W) (x : W → Vec I) (B : ℝ) :
    gramMoment μ (crop x B) 2 = kernelPair μ x (crop x B) := by
  apply congrArg μ.avg
  funext i j
  rcases (crop_drop x B).kernel_cases i j with he|⟨he,_⟩
  · rw [he,sq]
  rw [he,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]


end Localize

end Residual

end Subthree.Frob
