import Subthree.FixedBranch

/-! The two orientations of the central node give the same price when exactly one side is active. -/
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

lemma graft_right_op [Subsingleton S₀] (h : ThreeOps μ n x y z b)
    (ha : Op A b) (s : S₀) (hn : Op (atColumn B₀ s) b) :
    Op (graft (form μ n x y z) A B₀) (b^3) := by
  have hb := h.cost
  let G := edge (form μ n x y z) (atColumn B₀ s)
  have hg : Op G (b*b) := edge_op h hn
  have hk : Op (kron G (1 : Matrix P P ℝ)) (b*b*1) :=
    kron_op hg (identity_op P) (by positivity) zero_le_one
  have ht : Op (kron G (1 : Matrix P P ℝ) * A) (b*b*1*b) :=
    Op.trans hk (by positivity) ha
  rw [show b*b*1*b = b^3 by ring] at ht
  intro _ _ X
  exact same_op (outOrder I R₀ P) (addFixed Q s)
    (graft_right (form μ n x y z) A B₀ s) ht X

lemma swap_center (h : ThreeOps μ n x y z b) : ThreeOps μ n x z y b :=
  ⟨h.cost,Localize.flip_op h.cost h.first,h.third,h.second⟩

end Fork

end Localize

end Residual

end Subthree.Frob
