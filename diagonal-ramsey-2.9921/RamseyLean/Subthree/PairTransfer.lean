import Subthree.TestProjection

/-! Control a test against an arbitrary bounded array using small tests against regular ones. -/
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

lemma pair_cauchy (hn : 0 < n) (hx : n*gramMoment μ x 2 ≤ D)
    (hy : n*gramMoment μ y 2 ≤ C) :
    n*kernelPair μ x y ≤ √(D*C) := by
  have hd := (mul_nonneg hn.le (gram_nonneg _ _ _)).trans hx
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (Quad.Partition.square_cs μ (kernel x) (kernel y))
    (sq_nonneg n)).trans
  apply le_trans _ (mul_le_mul hx hy (mul_nonneg hn.le (gram_nonneg _ _ _)) hd)
  unfold gramMoment
  exact le_of_eq (by ring)

theorem pair_transfer (ht : RegularTest μ x n B M ε) (hn : 0 < n) (hb : 0 < B)
    (hf : n^2*gramMoment μ x 4 ≤ M) (hx : n*gramMoment μ x 2 ≤ D)
    (hy : n*gramMoment μ y 2 ≤ C) (hl : ∀ i, ‖y i‖ ≤ q) (hd : 0 < δ) :
    n*kernelPair μ x y ≤ √((ε+(M+2*(D/δ))/B)*C)+δ*q^2 := by
  classical
  obtain ⟨s⟩ := spectrum (analysis μ x)ᵀ (show (0:ℝ) ≤ 1 by norm_num)
  have he : μ.mean (fun i => ‖s.E (δ/n)*x i‖^2) ≤ D/δ := by
    rw [le_div_iff₀' hd]
    have hu := (mul_le_mul_of_nonneg_left (high_length s (δ/n)) hn.le).trans hx
    rwa [← mul_assoc,mul_div_cancel₀ _ hn.ne'] at hu
  rw [pair_split (s.isProj (δ/n)),mul_add]
  exact add_le_add (pair_cauchy hn (projected_energy ht hn hb hf (s.isProj _) he) hy)
    ((mul_le_mul_of_nonneg_left (pair_low s (div_pos hd hn) hl) hn.le).trans_eq
      (by field_simp))


end Localize

end Residual

end Subthree.Frob
