import Subthree.FixedBranchOp

/-! Exchange the left and right branches by permuting all three sets of indices. -/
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

omit [Fintype I] [Fintype P] [Fintype Q] [Fintype R₀] [Fintype S₀] in
lemma graft_swap (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (A : Matrix (J × P) Q ℝ) (B : Matrix (K × R₀) S₀ ℝ)
    (p : I × (R₀ × P)) (q : S₀ × Q) :
    graft (form μ n x y z) A B
      (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm R₀ P) p) (Equiv.prodComm S₀ Q q) =
      graft (form μ n x z y) B A p q := by
  rw [graft,graft,Matrix.of_apply,Matrix.of_apply,← (Equiv.prodComm K J).sum_comp]
  apply sum_congr rfl
  rintro ⟨k,j⟩ _
  change form μ n x y z p.1 (j,k) * (A (j,p.2.2) q.2 * B (k,p.2.1) q.1) = _
  rw [form_flip,mul_comm (A _ _)]

lemma graft_left_op [Subsingleton Q] (h : ThreeOps μ n x y z b)
    (q : Q) (hn : Op (atColumn A q) b) (hc : Op B₀ b) :
    Op (graft (form μ n x y z) A B₀) (b^3) :=
  same_op (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm R₀ P)) (Equiv.prodComm S₀ Q)
    (graft_swap μ n x y z A B₀) (graft_right_op (swap_center h) hc q hn)

end Fork

end Localize

end Residual

end Subthree.Frob
