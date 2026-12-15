import Subthree.CubicEntries

/-! On simple columns the cubic tensor acts by the two contractions. -/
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

lemma cubic_apply (U : Matrix (I × J) K ℝ) (u : Vec I) (v : Vec J) :
    cubic U*prodVec u v = pack (kron (left U v) (right U u)*U) := by
  ext p t
  cases t
  change _ = (kron (left U v) (right U u)*U) p.1 p.2
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [cubic,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => (contract_entry U u v p r).symm

omit [Fintype K] in
lemma supported_product (hf : IsProj F) (hg : IsProj G)
    (A : Matrix (I × J) K ℝ) (u : Vec I) (v : Vec J) :
    kron (left (kron F G*A) v) (right (kron F G*A) u) * (kron F G*A) =
      kron (left (kron F G*A) v) (right (kron F G*A) u) * A := by
  rw [← Matrix.mul_assoc]
  erw [← Matrix.mul_kronecker_mul,left_support hf hg,right_support hf hg]
  rfl

lemma Sample.cubic_bound (h : Sample μ z x y A n D B k) (hf : IsProj F) (hg : IsProj G)
    (hs : Stable A F G k η) (ha : 0 ≤ η) (u : Vec I) (v : Vec J) :
    ‖cubic (kron F G*A)*prodVec u v‖^2 ≤ (1+D*B^2)^2*η/k*‖v‖^2*‖u‖^2 := by
  rw [cubic_apply,pack_norm,supported_product hf hg]
  exact h.effects hf hg hs ha u v


end Middle

end Localize

end Residual

end Subthree.Frob
