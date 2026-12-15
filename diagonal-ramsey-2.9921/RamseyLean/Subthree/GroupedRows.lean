import Subthree.GroupedSequence

/-! The grouped full moment is a moment tensor with a distinguished ordinary slot, uniform length bounds and all required Gram moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping
variable [∀ i, Nonempty (I i)] (h : Regime μ x n d b a c)
  (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

abbrev testedMoment (T : Test (Arr C I) (Arr C I)) :=
  applyRight g g (mass A h.moments f) T

variable {P T : Test (Arr C I) (Arr C I)}

omit [∀ i, Nonempty (I i)] in
lemma grouped_rows (p : B) (ht : Budget n T) :
    ∃ H : ℝ, ∃ F : ℕ → ℝ,
    Trim.MomentRows n (grouped g (testedMoment h g f T)) μ (.inl p)
      H a (Slots.sourcePrice d c) F := by
  obtain ⟨D,hD,hu⟩ := ht
  obtain ⟨M,_,hm⟩ := mask_bound f
  let F := Weighted.momentBound a c
  let G := powerCost C F
  refine ⟨max d (M^2*((G 2+1)*√D)),joinedCost F (weightedCost G M),?_⟩
  filter_upwards [h.prior,hu,hm,T.bound] with i hi hv hf ho
  have ht : ‖T.val i‖ ≤ √D*n i := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hD.le]
  have hx := Slots.prior_envelope hi
  let y := compressed (x i) (T.val i) (f.f i)
  refine ⟨stacked B (x i) y,
    stacked_rows p hi (compressed_bound ho hf hx) (compressed_size ho hf hx ht),?_⟩
  change Grouping.pack g ((applyRight g g (mass A h.moments f) T).val i) = _
  rw [compressed_moment h g f T i,stacked_average]

end Retain

end Residual

end Subthree.Frob
