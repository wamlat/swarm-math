import Subthree.BatchFourth

/-! An estimate against rank-one observations only pays for the largest block. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable {p : L → Matrix I I ℝ} {l : L → Matrix J J ℝ}

lemma fixed_product (hp : IsProj P) (hq : IsProj Q) (v : Vec I) (u : Vec J)
    (Z : Vec (I × J)) :
    ⟪kron P Q*Z,prodVec v u⟫ = ⟪kron P Q*Z,prodVec (P*v) (Q*u)⟫ := by
  rw [← kron_product,real_inner_comm (kron _ _ * prodVec _ _) _,move_left _ (prodVec _ _),
    (pair_proj hp hq).symm,← Matrix.mul_assoc,(pair_proj hp hq).square,real_inner_comm]

lemma prod_norm_sum (hp : Blocks p d) (hl : Blocks l d) (v : Vec I) (u : Vec J) :
    ∑ j, ‖prodVec (p j*v) (l j*u)‖ ≤ ‖v‖*‖u‖ := by
  simp only [prodVec,box_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖p j*v‖) (fun j => ‖l j*u‖)).trans
    (mul_le_mul (hp.bessel univ v) (hl.bessel univ u) (by positivity) (by positivity))

lemma block_dual (hp : Blocks p d) (hl : Blocks l d) (Z : Vec (I × J))
    {v : Vec I} {u : Vec J} (hv : ‖v‖ ≤ B) (hu : ‖u‖ ≤ B) :
    |∑ j, ⟪kron (p j) (l j)*Z,prodVec v u⟫| ≤
      √(√(∑ j, ‖kron (p j) (l j)*Z‖^4))*B^2 := by
  have hh : ∀ j, ‖kron (p j) (l j)*Z‖ ≤ √(√(∑ j, ‖kron (p j) (l j)*Z‖^4)) := by
    intro j
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact single_le_sum (f := fun j => ‖kron (p j) (l j)*Z‖^4)
      (fun i _ => by positivity) (mem_univ j)
  have hB := (norm_nonneg _).trans hv
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((prod_norm_sum hp hl v u).trans ((mul_le_mul hv hu (norm_nonneg _) hB).trans_eq
      (sq B).symm)) (Real.sqrt_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [fixed_product (hp.proj j) (hl.proj j)]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _))


end Middle

end Localize

end Residual

end Subthree.Frob
