import Subthree.ReverseTests

/-! Collect the rank bounds for either orientation, including every internal split except the higher equal splits. -/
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

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
lemma twice : reverse (reverse g) = g := by
  ext (i|j) <;> rfl

theorem unequal_rank (hz : Decomp h z f) (hl : NoPrimitive μ x (Fintype.card A - 1))
    (hb : 0 < Fintype.card B) (hc : 0 < Fintype.card C) (he : Fintype.card B ≠ Fintype.card C) :
    Light n (min (Fintype.card B) (Fintype.card C)) g z := by
  intro J _ X hx
  have : Nonempty B := Fintype.card_pos_iff.mp hb
  have : Nonempty C := Fintype.card_pos_iff.mp hc
  rcases lt_or_gt_of_ne he with hs|hs
  · rw [min_eq_left hs.le] at hx
    exact unequal h g z f hz hl hs X hx
  have ht : Light n (Fintype.card C) (reverse (reverse g)) z :=
    Light.turn (unequal h (reverse g) z f hz hl hs)
  rw [twice] at ht
  rw [min_eq_right hs.le] at hx
  exact ht X hx

theorem internal_rank (hz : Decomp h z f) (hl : NoPrimitive μ x (Fintype.card A - 1))
    (hb : 2 ≤ Fintype.card B) (hc : 2 ≤ Fintype.card C)
    (he : Fintype.card B = Fintype.card C → Fintype.card B = 2) :
    Sparse n g z := by
  intro J _ X ht
  by_cases hs : Fintype.card B = Fintype.card C
  · have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
    exact two_side_rank h g z f hz (he hs) X ht
  exact Light.sparse (unequal_rank h g z f hz hl (by omega) (by omega) hs) h.grows (le_min hb hc) X ht

end Retain

end Residual

end Subthree.Frob
