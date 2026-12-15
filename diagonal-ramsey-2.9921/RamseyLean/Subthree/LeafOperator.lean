import Subthree.LeafOrientation

/-! All splits of a two-input node satisfy the branch hypothesis. -/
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
variable [Nonempty H]
  {L₀ : Matrix J (Bool → H) ℝ} {R₁ : Matrix K (Bool → H) ℝ}
  {X Y : Bool → W → Vec H} {S : Finset (Bool ⊕ Bool)}

lemma node_active (c : Bool) (h : ThreeOps μ n y (X false) (X true) b) :
    Op (slice (node μ n y X) {c}) b := by
  have ht : Op (form μ n (X c) y (X (!c))) b := by
    cases c
    · exact h.second
    · exact h.third
  intro _ _ Z
  exact same_op (Equiv.prodCongr (Equiv.refl J) (other c H)) (solo c H)
    (node_slice μ n y X c) (Op.transpose ht h.cost) Z

lemma node_branch (h : ThreeOps μ n y (X false) (X true) b) :
    Branch (node μ n y X) b := by
  have he : Op (node μ n y X) b := leaf_op h.first
  refine ⟨he,?_⟩
  intro P hp
  by_cases hu : P = univ
  · subst P
    exact full_op he h.cost
  have hh := mem_cuts.mpr ⟨hp,Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hu⟩⟩
  rcases bool_cut P hh with rfl|rfl
  · exact node_active false h
  · exact node_active true h

end Fork

end Localize

end Residual

end Subthree.Frob
