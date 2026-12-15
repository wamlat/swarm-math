import Subthree.OnePairCut

/-! Each separated pair costs a factor of the inverse power while a pair wholly on the right is bounded. -/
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

lemma small_side (p : Bool → Prop) [DecidablePred p] (hp : ¬∀ t, p t) :
    Fintype.card (Pos p) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  apply Subtype.ext
  cases a <;> cases b
  · rfl
  · exact (hp (by rintro (_|_) <;> assumption)).elim
  · exact (hp (by rintro (_|_) <;> assumption)).elim
  rfl

lemma Regime.pair_rate (h : Regime μ x n d b a c) (p : Bool → Prop)
    [DecidablePred p] (hp : ¬∀ t, p t) (f : Mask W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, Op (flat (splitBy p (I i)) ((mass Bool h.moments f).val i))
      (C/(n i:ℝ)^Fintype.card (Pos p)) := by
  rcases (small_side p hp).eq_or_lt with hs|hs
  · obtain ⟨M,hM,hf⟩ := mask_bound f
    refine ⟨M*b,(mul_pos hM h.cost).le,?_⟩
    filter_upwards [h.prior,hf] with i hi hu
    rw [hs,pow_one]
    intro _ _ Z
    exact separated p hs hi hM.le hu Z
  have hz : Fintype.card (Pos p) = 0 := by omega
  obtain ⟨C,hC⟩ := (mass Bool h.moments f).controlled.bound
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hC] with i hi
  rw [hz,pow_zero,div_one]
  intro _ _ Z
  refine Op.weaken (op_of_frob _) ?_ Z
  rw [flat_norm]
  exact hi.trans (le_abs_self _)

end Retain

end Residual

end Subthree.Frob
