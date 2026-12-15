import Subthree.GraftBoth

/-! When the right branch has no inputs, orient the central tensor from its left edge towards its other two edges. -/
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

def edge (T : Matrix I (J × K) ℝ) (N : Matrix K R₀ ℝ) : Matrix (I × R₀) J ℝ :=
  Matrix.of fun p j => ∑ k, T p.1 (j,k) * N k p.2

omit [Fintype J] [Fintype R₀] in
lemma edge_form [DecidableEq I] (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (N : Matrix K R₀ ℝ) :
    edge (form μ n x y z) N =
      kron (1 : Matrix I I ℝ) Nᵀ * (form μ n y x z)ᵀ := by
  ext ⟨i,r⟩ j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
  · rw [edge,Matrix.of_apply]
    apply sum_congr rfl
    intro k _
    change _ = (1 : Matrix I I ℝ) i i * N k r * form μ n y x z j (i,k)
    rw [Matrix.one_apply_eq,one_mul,mul_comm,form_flip μ n x y z,form_rotate μ n x z y]
  intro l _ hl
  apply sum_eq_zero
  intro k _
  change (1 : Matrix I I ℝ) i l * N k r * _ = _
  rw [Matrix.one_apply_ne hl.symm,zero_mul,zero_mul]

lemma edge_op (h : ThreeOps μ n x y z b) {N : Matrix K R₀ ℝ} (hn : Op N b) :
    Op (edge (form μ n x y z) N) (b*b) := by
  classical
  rw [edge_form]
  have hb := h.cost
  have hk : Op (kron (1 : Matrix I I ℝ) Nᵀ) (1*b) :=
    kron_op (identity_op I) (Op.transpose hn hb) zero_le_one hb
  rw [one_mul] at hk
  intro L _ X
  rw [Matrix.mul_assoc,mul_assoc]
  exact (hk _).trans (mul_le_mul_of_nonneg_left (Op.transpose h.second hb X) hb)

end Fork

end Localize

end Residual

end Subthree.Frob
