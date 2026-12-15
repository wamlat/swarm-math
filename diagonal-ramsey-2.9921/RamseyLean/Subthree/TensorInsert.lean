import Subthree.StableEffects

/-! Insertion of a column in either tensor factor and contraction against that column. -/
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

open scoped Classical

def unit (I : Type) (i : I) : Vec I := Tensor.vec fun j => if j = i then 1 else 0

omit [Fintype I] in
lemma mul_unit (A : Matrix I K ℝ) (i : I) (k : K) : (A*unit K k) i () = A i k := by
  simp [Matrix.mul_apply,unit,Tensor.vec]

omit [Fintype I] in
lemma column_ext {X Y : Matrix I K ℝ} (he : ∀ u : Vec K, X*u = Y*u) : X = Y := by
  ext i k
  rw [← mul_unit X i k,he,mul_unit]

def intoLeft (I : Type) (v : Vec J) : Matrix (I × J) I ℝ :=
  Matrix.of fun p i => if p.1 = i then v p.2 () else 0

def intoRight (J : Type) (u : Vec I) : Matrix (I × J) J ℝ :=
  Matrix.of fun p j => if p.2 = j then u p.1 () else 0

omit [Fintype J] in
lemma left_insert (u : Vec I) (v : Vec J) : intoLeft I v*u = prodVec u v := by
  ext ⟨i,j⟩ t
  cases t
  simp [intoLeft,prodVec,Matrix.mul_apply,box,Tensor.vec,mul_comm]

omit [Fintype I] in
lemma right_insert (u : Vec I) (v : Vec J) : intoRight J u*v = prodVec u v := by
  ext ⟨i,j⟩ t
  cases t
  simp [intoRight,prodVec,Matrix.mul_apply,box,Tensor.vec]

lemma contract_left (u : Vec I) (v v' : Vec J) :
    (intoLeft I v)ᵀ*prodVec u v' = ⟪v,v'⟫ • u := by
  apply vec_ext
  intro w
  rw [← move_left,left_insert,real_inner_smul_right,prodVec,prodVec,box_inner,mul_comm]

lemma contract_right (u u' : Vec I) (v : Vec J) :
    (intoRight J u)ᵀ*prodVec u' v = ⟪u,u'⟫ • v := by
  apply vec_ext
  intro w
  rw [← move_left,right_insert,real_inner_smul_right,prodVec,prodVec,box_inner]


end Middle

end Localize

end Residual

end Subthree.Frob
