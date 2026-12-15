import Subthree.OneInputRows

/-! Represent every weighted homogeneous moment by arrays meeting the hypotheses of the pairing theorem. -/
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

omit [∀ i, Nonempty (I i)] in
lemma Regime.mass_rows {p q : A} (hne : p ≠ q) :
    ∃ H : ℝ, ∃ F : ℕ → ℝ,
      Trim.MomentRows n (mass A h.moments f) μ p H a (Slots.sourcePrice d c) F := by
  obtain ⟨M,_,hm⟩ := mask_bound f
  let F := Weighted.momentBound a c
  refine ⟨max d (M^2*d),joinedCost F (weightedCost F M),?_⟩
  filter_upwards [h.prior,hm] with i hi hf
  have he : Coupling.energy (μ i) (x i) ≤ d*n i := (μ i).mean_le hi.size
  have hx := Slots.prior_envelope hi
  refine ⟨Grouping.put q (x i) (fun w => f.f i w • x i w),
    put_rows hne hi.power.le (Slots.prior_source hi) hx (weight_moment hx hf)
      he (weight_size he hf),?_⟩
  rw [Trim.averageWord]
  simp only [put_word]
  rfl

lemma mass_pairing (ha : 4 ≤ Fintype.card A)
    (hr : Trim.Ranks n z (mass A h.moments f)) :
    ⟪image z,image (mass A h.moments f)⟫ = 0 := by
  obtain ⟨p,_,q,_,hne⟩ := Finset.one_lt_card.mp
    (show 1 < (univ : Finset A).card by rw [card_univ]; omega)
  obtain ⟨H,F,hf⟩ := h.mass_rows f hne
  exact Trim.moment_pairing h.grows ha hf hr

end Retain

end Residual

end Subthree.Frob
