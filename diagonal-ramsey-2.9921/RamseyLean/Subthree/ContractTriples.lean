import Subthree.HighPairing

/-! Contract a pair of three-index arrays along their last index. The other two index sets can be arbitrary groups of slots. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open scoped Classical
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : I → J → K → ℝ} {G : U → V → K → ℝ}

def leg (F : I → J → K → ℝ) : Matrix (K × J) I ℝ :=
  Matrix.of fun p i => F i p.2 p.1

def reverseLeg (F : I → J → K → ℝ) : J → I → K → ℝ := fun j i => F i j

def rotate (F : I → J → K → ℝ) : J → K → I → ℝ := fun j k i => F i j k

def baseLeg (F : I → J → K → ℝ) : Matrix K (I × J) ℝ :=
  Matrix.of fun k p => F p.1 p.2 k

def bond (F : I → J → K → ℝ) (G : U → V → K → ℝ) : Matrix (I × U) (J × V) ℝ :=
  Matrix.of fun p q => ∑ k, F p.1 q.1 k * G p.2 q.2 k

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma bond_reverse (F : I → J → K → ℝ) (G : U → V → K → ℝ) :
    bond (reverseLeg F) (reverseLeg G) = (bond F G)ᵀ := rfl

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma bond_wire [DecidableEq K] (F : I → J → K → ℝ) (G : U → V → K → ℝ) :
    bond F G = wire ((leg (reverseLeg F)).submatrix (Equiv.prodComm I K) (Equiv.refl _))
      (1 : Matrix K K ℝ) (leg G)ᵀ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [bond,wire,leg,reverseLeg,Matrix.one_apply,mul_comm]

end Trim

end Residual

end Subthree.Frob
