import Subthree.TreeSingle

/-! Every proper evaluation with at least one fixed input on each side is controlled by three types of matrix section. -/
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

structure SmallBranch (μ : Weights W) (L : Matrix J (A → H) ℝ) (X : A → W → Vec H)
    (a : ℝ) : Prop where
  bound : ∀ P ∈ cuts univ, quartic μ (response L X P) ≤ a

def smallPrice (b a : ℝ) := max a (b^2*a)

lemma tree_cases (he : P.disjSum Q = S) (hp : P.Nonempty) (hq : Q.Nonempty)
    (hs : S ≠ univ) (ht : ThreeOps μ n x y z b)
    (hl : SmallBranch μ L₀ X a) (hr : SmallBranch μ R₁ Y a)
    (hL : quartic μ (fun i => sectionMat μ n y x z (evaluate L₀ X i)) ≤ a)
    (hR : quartic μ (fun i => sectionMat μ n z x y (evaluate R₁ Y i)) ≤ a) :
    partialCost μ (tree (form μ n x y z) L₀ R₁) (Sum.elim X Y) S ≤ smallPrice b a := by
  by_cases hp' : P = univ
  · subst P
    have hq' : Q ≠ univ := by
      rintro rfl
      apply hs
      rw [← he]
      ext i
      cases i <;> simp
    have hc := hr.bound Q (mem_cuts.mpr ⟨hq,
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hq'⟩⟩)
    exact (right_active he hL hc).trans (le_max_left _ _)
  have hc := hl.bound P (mem_cuts.mpr ⟨hp,
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hp'⟩⟩)
  by_cases hq' : Q = univ
  · subst Q
    exact (left_active he hc hR).trans (le_max_left _ _)
  have hd := hr.bound Q (mem_cuts.mpr ⟨hq,
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hq'⟩⟩)
  exact (tree_both he ht hc hd).trans (le_max_right _ _)

end Fork

end Localize

end Residual

end Subthree.Frob
