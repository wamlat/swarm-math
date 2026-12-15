import Subthree.RelabelMatrix

/-! Contract two branches with a central tensor and leave all unused leaf coordinates among the output indices. -/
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

def graft (T : Matrix I (J × K) ℝ) (A : Matrix (J × P) Q ℝ) (B : Matrix (K × R₀) S₀ ℝ) :
    Matrix (I × (P × R₀)) (Q × S₀) ℝ :=
  Matrix.of fun p q => ∑ l : J × K, T p.1 l * (A (l.1,p.2.1) q.1 * B (l.2,p.2.2) q.2)

def side (A : Matrix (J × P) Q ℝ) (u : Vec Q) := flatten (A*u)

omit [Fintype I] [Fintype P] [Fintype R₀] in
lemma graft_action (T : Matrix I (J × K) ℝ) (A : Matrix (J × P) Q ℝ)
    (B : Matrix (K × R₀) S₀ ℝ) (u : Vec Q) (v : Vec S₀) :
    flatten (graft T A B * prodVec u v) = T * kron (side A u) (side B v) := by
  ext i ⟨p,r⟩
  change ∑ q, graft T A B (i,p,r) q * prodVec u v q () = _
  rw [Matrix.mul_apply]
  simp only [graft,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨j,k⟩ _
  change _ = T i (j,k) * ((A*u) (j,p) () * (B*v) (k,r) ())
  rw [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro s _
  change _ * (u q () * v s ()) = _
  ring

end Fork

end Localize

end Residual

end Subthree.Frob
