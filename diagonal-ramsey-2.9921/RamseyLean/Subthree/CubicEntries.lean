import Subthree.ProductTests

/-! Coordinates of the two contractions and the rectangular cubic tensor. -/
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

lemma left_entry (U : Matrix (I × J) K ℝ) (v : Vec J) (a : K) (i : I) :
    left U v a i = ∑ j, U (i,j) a * v j () := by
  have hh := left_transpose U v (unit K a)
  rw [← Matrix.transpose_apply (left U v) i a,← mul_unit ((left U v)ᵀ) i a,hh,Matrix.mul_apply]
  exact sum_congr rfl fun j _ =>
    congrArg (· * v j ()) (mul_unit U (i,j) a)

lemma right_entry (U : Matrix (I × J) K ℝ) (u : Vec I) (b : K) (j : J) :
    right U u b j = ∑ i, U (i,j) b * u i () := by
  have hh := right_transpose U u (unit K b)
  rw [← Matrix.transpose_apply (right U u) j b,← mul_unit ((right U u)ᵀ) j b,hh,Matrix.mul_apply]
  exact sum_congr rfl fun i _ =>
    congrArg (· * u i ()) (mul_unit U (i,j) b)

def cubic (U : Matrix (I × J) K ℝ) : Matrix ((K × K) × K) (I × J) ℝ :=
  Matrix.of fun p t =>
    ∑ r : I × J, U (r.1,t.2) p.1.1 * U (t.1,r.2) p.1.2 * U r p.2

lemma contract_entry (U : Matrix (I × J) K ℝ) (u : Vec I) (v : Vec J)
    (p : (K × K) × K) (r : I × J) :
    (kron (left U v) (right U u)) p.1 r * U r p.2 =
    ∑ t : I × J, U (r.1,t.2) p.1.1 * U (t.1,r.2) p.1.2 * U r p.2 * prodVec u v t () := by
  change left U v p.1.1 r.1 * right U u p.1.2 r.2 * U r p.2 = _
  rw [left_entry,right_entry,Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change _ = _ * (u i () * v j ())
  ring


end Middle

end Localize

end Residual

end Subthree.Frob
