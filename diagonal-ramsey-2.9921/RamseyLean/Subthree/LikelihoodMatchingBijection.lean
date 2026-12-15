import Subthree.LikelihoodMatchingRestriction

/-! Coordinate-preserving pairings are in bijection with families of pairings, one per coordinate. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable [DecidableEq I] (t : A → I)

def mergeMatching (y : ∀ i, Matching (Fiber t i)) : Within t := by
  have hf (a : A) : merged t y a ≠ a := fun h =>
    partner_ne (y (t a)) (⟨a,rfl⟩ : Fiber t (t a)) (Subtype.ext h)
  have hh (a : A) : merged t y (merged t y a) = a := by
    change merged t y ((y (t a)).val ⟨a,rfl⟩).val = a
    rw [merged_apply,partner_twice]
  exact ⟨⟨merged t y,matching_of_involution hf hh⟩,fun a =>
    ((y (t a)).val ⟨a,rfl⟩).property⟩

def fibersEquiv : Within t ≃ ∀ i, Matching (Fiber t i) where
  toFun := onFibers t
  invFun := mergeMatching t
  left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inv y := by
    funext i
    apply Subtype.ext
    funext a
    exact Subtype.ext (merged_apply t y i a)

end Subthree.Frob.Residual.Retain
