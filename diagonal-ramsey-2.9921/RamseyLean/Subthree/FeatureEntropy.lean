import Subthree.FeatureCode

/-! Sum the feature costs to obtain the entropy bound, allowing a countable feature space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {Ω : Type} {H : Ω → W → ℝ} {e κ : W → ℝ} {γ : Ω → ℝ}

variable [DecidableEq W] {A : Axes W}

lemma Expansion.entropy (h : Expansion (A.mat e) H) (hg : ∀ o, 0 < γ o)
    (ht : HasSum γ r) (hc : ∀ i, HasSum (fun o => H o i^2*(-log (γ o))) (κ i)) :
    spectralCost e ≤ (∑ i, κ i) + r := by
  have hs : HasSum (fun o => ∑ i, mapped A.Qᵀ H o i^2*(-log (e i))) (spectralCost e) := by
    unfold spectralCost
    refine hasSum_sum (f := fun i o => mapped A.Qᵀ H o i^2*(-log (e i))) ?_
    intro i _
    have hu := h.axes.square i
    rw [Matrix.diagonal_apply_eq] at hu
    exact hu.mul_right _
  have hu : HasSum (fun o => ∑ i, H o i^2*(-log (γ o))) (∑ i, κ i) :=
    hasSum_sum (f := fun i o => H o i^2*(-log (γ o))) fun i _ => hc i
  rw [← hs.tsum_eq,← (hu.add ht).tsum_eq]
  apply hs.summable.tsum_le_tsum _ (hu.add ht).summable
  intro o
  have he := h.axes.code o (hg o)
  rwa [mapped_norm,sum_mul] at he


end Coupling

end Subthree.Frob
