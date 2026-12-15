import Subthree.PairGramBound

/-! If all free slots of the second triple are on one side, the contraction is multiplication by a bounded map with an identity factor. -/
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

open Localize.Fork (addFixed)

def intactMap (G : U → V → K → ℝ) (v : V) : Matrix U K ℝ :=
  Matrix.of fun u k => G u v k

lemma intact_op [Subsingleton V] (v : V) (hg : Op (baseLeg G) b) (hb : 0 ≤ b) :
    Op (intactMap G v) b := by
  intro _ _ X
  refine same_op (addFixed U v).symm (Equiv.refl K) ?_ (Op.transpose hg hb) X
  rintro ⟨u,w⟩ k
  rw [Subsingleton.elim w v]
  rfl

lemma intact_gram [Subsingleton V] (F : I → J → K → ℝ) (v : V)
    (hg : Op (baseLeg G) b) (hb : 0 ≤ b) :
    ‖(bond F G)ᵀ * bond F G‖ ≤ b^2*‖(leg (reverseLeg F))ᵀ * leg (reverseLeg F)‖ := by
  let Y := kron (1 : Matrix I I ℝ) (intactMap G v)
  let M := (leg (reverseLeg F)).submatrix (Equiv.prodComm I K) (Equiv.refl J)
  have hy : Op Y b := by
    intro _ _ X
    simpa only [one_mul] using kron_op (identity_op I) (intact_op v hg hb) zero_le_one hb X
  have he : ∀ i j, bond F G (Equiv.refl _ i) (addFixed J v j) = (Y*M) i j := by
    rintro ⟨i,u⟩ j
    dsimp only [Y,Equiv.refl_apply]
    rw [thread_entry]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [same_fourth _ _ he]
  exact (gram_left M hb hy).trans_eq (congrArg (b^2 * ·) (reindex_fourth _ _ _))

end Trim

end Residual

end Subthree.Frob
