import Subthree.GraftMatrix

/-! The parallel map of the two branches is a row permutation of their Kronecker product. -/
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

def parallel (A : Matrix (J × P) Q ℝ) (B : Matrix (K × R₀) S₀ ℝ) :
    Matrix ((J × K) × (P × R₀)) (Q × S₀) ℝ :=
  Matrix.of fun p q => A (p.1.1,p.2.1) q.1 * B (p.1.2,p.2.2) q.2

def shuffle (J K P R : Type) : (J × P) × (K × R) ≃ (J × K) × (P × R) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma parallel_op (ha : Op A b) (hc : Op B₀ b) (hb : 0 ≤ b) :
    Op (parallel A B₀) (b*b) :=
  same_op (A := parallel A B₀) (B := kron A B₀) (shuffle J K P R₀) (Equiv.refl _)
    (fun _ _ => rfl) (kron_op ha hc hb hb)

lemma graft_norm (T : Matrix I (J × K) ℝ) (A : Matrix (J × P) Q ℝ)
    (B : Matrix (K × R₀) S₀ ℝ) (u : Vec Q) (v : Vec S₀) :
    ‖graft T A B * prodVec u v‖ = ‖T * kron (side A u) (side B v)‖ := by
  rw [← graft_action]
  exact (flat_norm (Equiv.refl _) _).symm

end Fork

end Localize

end Residual

end Subthree.Frob
