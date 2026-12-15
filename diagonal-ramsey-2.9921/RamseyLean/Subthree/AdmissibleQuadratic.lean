import Subthree.FourTerms

/-! The quadratic square generators satisfy the common projection
hypotheses, with the algebra of preservers of mixed products. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable [∀ i, DecidableEq (I i)]

lemma Family.flatten_span (hx : Family μ n x) :
    pairs hx.moments Four ≤
      (traceSpan n (algebra μ I n)).topologicalClosure.comap (flattenFour I).lift.toLinearMap := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨D,_,_,e,f,rfl⟩
    change (flattenFour I).lift (image (pairedVector hx.moments e f)) ∈
      (traceSpan n (algebra μ I n)).topologicalClosure
    rw [Maps.lift_image]
    exact (traceSpan n (algebra μ I n)).le_topologicalClosure
      (traceSpan_of (hx.four_term e f))
  exact (traceSpan n (algebra μ I n)).isClosed_topologicalClosure.preimage
    (flattenFour I).lift.continuous

theorem Family.trace (hx : Family μ n x) (hn : Tendsto n U atTop) :
    (algebra μ I n).Approximates n (fun i => (n i:ℝ) • gram (matrix μ x x) i) := by
  obtain ⟨k,P,hP,hs⟩ := hx.projection
  let G := (flattenFour I).sectionMap (mass Four hx.moments (Mask.unit W))
  have he : G.val = gram (matrix μ x x) := funext (flatten_gram hx.moments)
  have hg : image G ∈ (traceSpan n (algebra μ I n)).topologicalClosure := by
    unfold G
    rw [← Maps.lift_image]
    exact hx.flatten_span (hx.pairings hn Four (Mask.unit W))
  rw [← he]
  apply closed_trace hn (Nat.cast_nonneg k) hP _ hg
  filter_upwards [hs] with i hi
  refine ⟨?_,hi.2⟩
  rw [he,gram,Matrix.mul_assoc,hi.1]

variable [∀ i, DecidableEq (W i)]

theorem admissible (hn : Tendsto n U atTop) (hr : Room I n) :
    Generator.Admissible (family μ I n) where
  packed := packed hn hr
  support := fun _ h => supported hn h
  algebra := by
    intro A ha
    refine ⟨algebra μ I n,?_,insertions ha⟩
    obtain ⟨x,hx,he⟩ := ha
    rw [Support.TraceCondition,he]
    exact hx.trace hn

theorem square_admissible (hn : Tendsto n U atTop) :
    Generator.Admissible (family μ (Index n) n) := admissible hn (room hn)

end Quad
end Subthree.Frob
