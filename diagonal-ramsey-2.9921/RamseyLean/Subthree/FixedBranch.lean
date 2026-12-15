import Subthree.GraftEdge

/-! A fixed right-hand branch reduces the contraction to a single application of the reoriented edge map. -/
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
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable {P Q R₀ S₀ : Type} [Fintype P] [Fintype Q] [Fintype R₀] [Fintype S₀]

variable {T₀ : Matrix I (J × K) ℝ} {A : Matrix (J × P) Q ℝ}
  {B₀ : Matrix (K × R₀) S₀ ℝ}

def atColumn (A : Matrix (J × P) Q ℝ) (q : Q) : Matrix J P ℝ :=
  Matrix.of fun j p => A (j,p) q

def outOrder (I R P : Type) : (I × R) × P ≃ I × (P × R) where
  toFun x := (x.1.1,x.2,x.1.2)
  invFun x := ((x.1,x.2.2),x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def addFixed (Q : Type) [Subsingleton S₀] (s : S₀) : Q ≃ Q × S₀ where
  toFun q := (q,s)
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

omit [Fintype I] [Fintype Q] [Fintype R₀] [Fintype S₀] in
lemma graft_right [DecidableEq P] [Subsingleton S₀]
    (T : Matrix I (J × K) ℝ) (A : Matrix (J × P) Q ℝ) (B : Matrix (K × R₀) S₀ ℝ)
    (s : S₀) (p : (I × R₀) × P) (q : Q) :
    graft T A B (outOrder I R₀ P p) (addFixed Q s q) =
      (kron (edge T (atColumn B s)) (1 : Matrix P P ℝ) * A) p q := by
  obtain ⟨⟨i,r⟩,l⟩ := p
  rw [graft,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · change _ = edge T (atColumn B s) (i,r) j * (1 : Matrix P P ℝ) l l * A (j,l) q
    rw [Matrix.one_apply_eq,mul_one,edge,Matrix.of_apply,sum_mul]
    apply sum_congr rfl
    intro k _
    change T i (j,k) * (A (j,l) q * B (k,r) s) = T i (j,k) * B (k,r) s * A (j,l) q
    ring
  intro m _ hm
  change edge T (atColumn B s) (i,r) j * (1 : Matrix P P ℝ) l m * A (j,m) q = _
  rw [Matrix.one_apply_ne hm.symm,mul_zero,zero_mul]

end Fork

end Localize

end Residual

end Subthree.Frob
