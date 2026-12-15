import Subthree.EmptyBranch

/-! Every nonempty split of the composed tensor has operator bound at most the cube of the local bound. -/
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
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

variable [Nonempty H]
  {T₀ : Matrix I (J × K) ℝ} {L₀ : Matrix J (A → H) ℝ} {R₁ : Matrix K (B → H) ℝ}
  {X : A → W → Vec H} {Y : B → W → Vec H}

lemma tree_operator (ht : ThreeOps μ n x y z b) (hl : Branch L₀ b)
    (hr : Branch R₁ b) (S : Finset (A ⊕ B)) (hs : S.Nonempty) :
    Op (slice (tree (form μ n x y z) L₀ R₁) S) (b^3) := by
  apply tree_op (Finset.toLeft_disjSum_toRight (u := S))
  by_cases hp : S.toLeft.Nonempty
  · by_cases hq : S.toRight.Nonempty
    · exact graft_both_op ht.first (hl.piece _ hp) (hr.piece _ hq) ht.cost
    · rw [not_nonempty_iff_eq_empty.mp hq]
      have : Subsingleton (Key (∅ : Finset B) H) := empty_unique
      exact graft_right_op ht (hl.piece _ hp) (noKeys B H) (empty_op hr.whole)
  · have hq : S.toRight.Nonempty := by
      by_contra h
      exact hs.ne_empty (S.toLeft_disjSum_toRight.symm.trans
        (Finset.disjSum_eq_empty.mpr ⟨not_nonempty_iff_eq_empty.mp hp,
          not_nonempty_iff_eq_empty.mp h⟩))
    rw [not_nonempty_iff_eq_empty.mp hp]
    have : Subsingleton (Key (∅ : Finset A) H) := empty_unique
    exact graft_left_op ht (noKeys A H) (empty_op hl.whole) (hr.piece _ hq)

end Fork

end Localize

end Residual

end Subthree.Frob
