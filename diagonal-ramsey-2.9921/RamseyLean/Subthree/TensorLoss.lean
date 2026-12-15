import Subthree.ImageBessel

/-! Complementary energy for a rectangular product of projections. -/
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

variable [DecidableEq I] [DecidableEq J]

lemma complement_energy (hp : IsProj P) (X : Matrix I K ℝ) :
    ‖(1-P)*X‖^2 = ‖X‖^2-‖P*X‖^2 := by
  rw [block_energy hp.compl,block_energy hp,Matrix.sub_mul,Matrix.one_mul,
    inner_sub_right,real_inner_self_eq_norm_sq]

lemma tensor_loss (hf : IsProj F) (hg : IsProj G) {v : Vec I} {u : Vec J}
    (hv : ‖v‖ ≤ B) (hu : ‖u‖ ≤ B) :
    ‖(1-kron F G)*prodVec v u‖^2 ≤
      B^2*(‖(1-F)*v‖^2+‖(1-G)*u‖^2) := by
  rw [complement_energy (pair_proj hf hg),kron_product,prodVec,prodVec,
    box_norm,box_norm,mul_pow,mul_pow]
  calc
    _ = ‖u‖^2*‖(1-F)*v‖^2+‖F*v‖^2*‖(1-G)*u‖^2 := by
      rw [complement_energy hf,complement_energy hg]
      ring
    _ ≤ _ := by
      rw [mul_add]
      have he := (proj_left hf v).trans hv
      gcongr

lemma Restricted.loss (h : Restricted μ n z x y A)
    (hi : Isotropic (analysis μ z) n R₀) (hn : 0 < n)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) (hf : IsProj F) (hg : IsProj G) :
    ‖A‖^2 - ‖kron F G*A‖^2 ≤ B^2*(n*μ.mean (fun i => ‖(1-F)*x i‖^2) +
      n*μ.mean (fun i => ‖(1-G)*y i‖^2)) := by
  rw [← complement_energy (pair_proj hf hg)]
  apply (h.bessel hi hn _).trans
  have he := μ.mean_mono fun i => tensor_loss hf hg (hx i) (hy i)
  rw [Weights.mean_scale,Weights.mean_add] at he
  exact (mul_le_mul_of_nonneg_left he hn.le).trans_eq (by ring)


end Middle

end Localize

end Residual

end Subthree.Frob
