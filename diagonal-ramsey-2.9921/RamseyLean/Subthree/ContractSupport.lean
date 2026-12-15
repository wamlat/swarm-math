import Subthree.TensorInsert

/-! Support and operator bounds for both contractions of the surviving matrix. -/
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

def left (U : Matrix (I × J) K ℝ) (v : Vec J) := Uᵀ * intoLeft I v
def right (U : Matrix (I × J) K ℝ) (u : Vec I) := Uᵀ * intoRight J u

omit [Fintype K] in
lemma left_apply (U : Matrix (I × J) K ℝ) (u : Vec I) (v : Vec J) :
    left U v*u = Uᵀ*prodVec u v := by rw [left,Matrix.mul_assoc,left_insert]

omit [Fintype K] in
lemma right_apply (U : Matrix (I × J) K ℝ) (u : Vec I) (v : Vec J) :
    right U u*v = Uᵀ*prodVec u v := by rw [right,Matrix.mul_assoc,right_insert]

omit [Fintype K] in
lemma compressed_apply (hf : IsProj F) (hg : IsProj G) (A : Matrix (I × J) K ℝ)
    (u : Vec I) (v : Vec J) :
    (kron F G*A)ᵀ*prodVec u v = Aᵀ*prodVec (F*u) (G*v) := by
  rw [Matrix.transpose_mul,(pair_proj hf hg).symm,Matrix.mul_assoc,kron_product]

omit [Fintype K] in
lemma left_support (hf : IsProj F) (hg : IsProj G) (A : Matrix (I × J) K ℝ)
    (v : Vec J) : left (kron F G*A) v*F = left (kron F G*A) v := by
  apply column_ext
  intro u
  rw [Matrix.mul_assoc,left_apply,left_apply,compressed_apply hf hg,compressed_apply hf hg,
    ← Matrix.mul_assoc,hf.square]

omit [Fintype K] in
lemma right_support (hf : IsProj F) (hg : IsProj G) (A : Matrix (I × J) K ℝ)
    (u : Vec I) : right (kron F G*A) u*G = right (kron F G*A) u := by
  apply column_ext
  intro v
  rw [Matrix.mul_assoc,right_apply,right_apply,compressed_apply hf hg,compressed_apply hf hg,
    ← Matrix.mul_assoc,hg.square]

lemma compressed_op (hf : IsProj F) (hg : IsProj G) (ho : Op A M) :
    Op (kron F G*A) M := by
  rw [← one_mul M]
  exact Op.trans (pair_proj hf hg).bound zero_le_one ho


end Middle

end Localize

end Residual

end Subthree.Frob
