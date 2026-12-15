import Subthree.TreeCases

/-! Use one slot of each color on each branch. A nonempty monochromatic complement leaves a fixed slot on both branches. -/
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

def colors : Finset (Bool ⊕ Bool) := {.inl false,.inr false}

lemma both_met (hm : Sᶜ ⊆ colors ∨ Sᶜ ⊆ colorsᶜ) :
    S.toLeft.Nonempty ∧ S.toRight.Nonempty := by
  rcases hm with he|he
  · have hx (i : Bool ⊕ Bool) (hi : i ∉ colors) : i ∈ S := by
      by_contra h
      exact hi (he (mem_compl.mpr h))
    exact ⟨⟨true,mem_toLeft.mpr (hx _ (by decide))⟩,
      ⟨true,mem_toRight.mpr (hx _ (by decide))⟩⟩
  · have hx (i : Bool ⊕ Bool) (hi : i ∈ colors) : i ∈ S := by
      by_contra h
      exact mem_compl.mp (he (mem_compl.mpr h)) hi
    exact ⟨⟨false,mem_toLeft.mpr (hx _ (by decide))⟩,
      ⟨false,mem_toRight.mpr (hx _ (by decide))⟩⟩

lemma tree_cuts (ht : ThreeOps μ n x y z b)
    (hl : SmallBranch μ L₀ X a) (hr : SmallBranch μ R₁ Y a)
    (hL : quartic μ (fun i => sectionMat μ n y x z (evaluate L₀ X i)) ≤ a)
    (hR : quartic μ (fun i => sectionMat μ n z x y (evaluate R₁ Y i)) ≤ a)
    {L κ : ℝ} (hc : smallPrice b a ≤ κ*n/L) :
    MonoCuts μ (tree (form μ n x y z) L₀ R₁) (Sum.elim X Y) colors n L κ := by
  intro S hs hm
  obtain ⟨hp,hq⟩ := both_met hm
  exact (tree_cases S.toLeft_disjSum_toRight hp hq
    (Finset.ssubset_iff_subset_ne.mp (mem_cuts.mp hs).2).2 ht hl hr hL hR).trans hc

end Fork

end Localize

end Residual

end Subthree.Frob
