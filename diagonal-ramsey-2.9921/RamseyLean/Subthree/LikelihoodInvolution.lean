import Subthree.LikelihoodMate

/-! Turn the orientation of each two-cycle into the partner map used by the Gaussian tensor. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable {f : A → A}

lemma matching_of_involution (hf : ∀ a, f a ≠ a) (hh : ∀ a, f (f a) = a) :
    f ∈ Set.range (mate (D := Idx A) (A := A)) := by
  let e := Equiv.ofBijective (orient f) ⟨orient_inj hh,orient_surj hf hh⟩
  have he : mate e = f := by
    funext a
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective a
    rw [partner]
    cases b
    · rfl
    exact (hh x.val).symm
  rw [← he]
  exact ⟨_,matching_spec e⟩

lemma partner_ne (m : Matching A) (a : A) : m.val a ≠ a := by
  rw [← enumeration_mate m]
  exact mate_ne _ _

lemma partner_twice (m : Matching A) (a : A) : m.val (m.val a) = a := by
  rw [← enumeration_mate m]
  exact mate_mate _ _

end Subthree.Frob.Residual.Retain
