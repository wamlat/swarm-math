import Subthree.RankCriterion

/-! At the first possible failure every unequal split has vanishing energy at rank little-o of the square of the smaller power. -/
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

variable (h : Regime μ x n d b a c) (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

theorem unequal [Nonempty B] [Nonempty C] (hz : Decomp h z f)
    (hl : NoPrimitive μ x (Fintype.card A - 1)) (hs : Fintype.card B < Fintype.card C) :
    Light n (Fintype.card B) g z := by
  apply light_of_capture h g z f hz
  apply pairings h.moments h.diffuse hl Fintype.card_pos
  have hg := Fintype.card_congr g
  rw [Fintype.card_sum] at hg ⊢
  omega

theorem Regime.failure (hm : 3 ≤ Fintype.card A)
    (hl : NoPrimitive μ x (Fintype.card A - 1)) (hf : ¬ Vanish μ (same A x)) :
    4 ≤ Fintype.card A ∧ ∃ z : Seq (Slots A I), ∃ f : Mask W,
      Decomp h z f ∧ image z ≠ 0 := by
  refine ⟨by by_contra! hh; exact hf (h.third A hm (by omega)),?_⟩
  obtain ⟨f,p,hp,v,hv,hz,he⟩ := first_failure h.moments h.diffuse hm hl hf
  obtain ⟨z,rfl⟩ := representative v
  exact ⟨z,f,⟨hv,by rwa [he,add_sub_cancel_left]⟩,hz⟩

end Retain

end Residual

end Subthree.Frob
