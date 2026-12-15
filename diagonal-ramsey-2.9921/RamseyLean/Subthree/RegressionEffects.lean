import Subthree.ContractBounds

/-! The two contractions of a compressed regression satisfy all the hypotheses of the paired test. -/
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

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

lemma Sample.left_effect (h : Sample μ z x y A n D B d) (hf : IsProj F) (hg : IsProj G)
    (v : Vec J) : Effect F (Middle.left (kron F G*A) v) d (D*B^2) ‖v‖ := by
  refine ⟨left_support hf hg A v,left_op (compressed_op hf hg h.op) (by positivity) v,?_⟩
  obtain ⟨R₀,hi⟩ := h.iso
  rw [← Matrix.frobenius_norm_transpose,Middle.left,Matrix.transpose_mul,
    Matrix.transpose_transpose,← Matrix.mul_assoc]
  apply (h.fit.bessel hi h.pos _).trans
  simp only [Matrix.mul_assoc,kron_product,contract_left]
  exact contract_variance h.right h.pos h.budget hg v (fun i => F*x i)
    (fun i => (proj_left hf _).trans (h.first i))

lemma Sample.right_effect (h : Sample μ z x y A n D B d) (hf : IsProj F) (hg : IsProj G)
    (u : Vec I) : Effect G (Middle.right (kron F G*A) u) d (D*B^2) ‖u‖ := by
  refine ⟨right_support hf hg A u,right_op (compressed_op hf hg h.op) (by positivity) u,?_⟩
  obtain ⟨R₀,hi⟩ := h.iso
  rw [← Matrix.frobenius_norm_transpose,Middle.right,Matrix.transpose_mul,
    Matrix.transpose_transpose,← Matrix.mul_assoc]
  apply (h.fit.bessel hi h.pos _).trans
  simp only [Matrix.mul_assoc,kron_product,contract_right]
  exact contract_variance h.left h.pos h.budget hf u (fun i => G*y i)
    (fun i => (proj_left hg _).trans (h.last i))

lemma Sample.effects (h : Sample μ z x y A n D B k) (hf : IsProj F) (hg : IsProj G)
    (hs : Stable A F G k η) (ha : 0 ≤ η) (u : Vec I) (v : Vec J) :
    ‖kron (Middle.left (kron F G*A) v) (Middle.right (kron F G*A) u)*A‖^2 ≤
      (1+D*B^2)^2*η/k*‖v‖^2*‖u‖^2 := by
  have hk : 0 < k := by exact_mod_cast h.dimension
  exact hs.pair hk ha (mul_nonneg h.budget (sq_nonneg _)) hf hg
    (h.left_effect hf hg v) (norm_nonneg _) (h.right_effect hf hg u) (norm_nonneg _)


end Middle

end Localize

end Residual

end Subthree.Frob
