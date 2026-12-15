import Subthree.ParallelBranches

/-! With active inputs on both sides, compose the parallel branches with the central map tensored with an identity. -/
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

omit [Fintype I] [Fintype Q] [Fintype S₀] in
lemma graft_both [DecidableEq (P × R₀)] (T : Matrix I (J × K) ℝ)
    (A : Matrix (J × P) Q ℝ) (B : Matrix (K × R₀) S₀ ℝ) :
    graft T A B = kron T (1 : Matrix (P × R₀) (P × R₀) ℝ) * parallel A B := by
  ext ⟨i,p⟩ q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [graft,Matrix.of_apply]
  apply sum_congr rfl
  intro t _
  symm
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · change T i t * (1 : Matrix (P × R₀) (P × R₀) ℝ) p p * _ = _
    rw [Matrix.one_apply_eq,mul_one]
    rfl
  intro q' _ hn
  change T i t * (1 : Matrix (P × R₀) (P × R₀) ℝ) p q' * _ = _
  rw [Matrix.one_apply_ne hn.symm,mul_zero,zero_mul]

lemma identity_op (I : Type) [Fintype I] [DecidableEq I] :
    Op (1 : Matrix I I ℝ) 1 := by
  intro _ _ X
  rw [Matrix.one_mul,one_mul]

lemma graft_both_op (ht : Op T₀ b) (ha : Op A b) (hc : Op B₀ b) (hb : 0 ≤ b) :
    Op (graft T₀ A B₀) (b^3) := by
  rw [graft_both]
  exact Op.weaken (Op.trans (kron_op ht (identity_op _) hb zero_le_one)
    (by positivity) (parallel_op ha hc hb)) (le_of_eq (by ring))

end Fork

end Localize

end Residual

end Subthree.Frob
