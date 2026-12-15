import Subthree.SpreadTransfer

/-! Any proper nonempty set of ordinary slots in the grouped tensor inherits the unequal-split estimate at its full exponent. -/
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
open Localize.Fork (joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {h : Regime μ x n d b a c} {g : B ⊕ C ≃ A} {z : Seq (Slots A I)} {f : Mask W}
  {P T : Test (Arr C I) (Arr C I)} {r : ℕ}

lemma EqualCase.ordinary (w : EqualCase h g z f P T) (e : D ⊕ E ≃ B)
    (hd : 0 < Fintype.card D) (he : 0 < Fintype.card E) :
    MatrixLight n (Fintype.card D)
      (fun i => spread e (mat g (testedMoment h g f T) i)) := by
  have : Nonempty D := Fintype.card_pos_iff.mp hd
  have hu : Fintype.card D < Fintype.card (E ⊕ C) := by
    have ht := Fintype.card_congr e
    rw [Fintype.card_sum] at ht ⊢
    have := w.split
    omega
  have : Nonempty (E ⊕ C) := Fintype.card_pos_iff.mp (hd.trans hu)
  have hh : Light n (Fintype.card D) (refineSlots g e) z :=
    unequal h _ z f w.decomp w.lower hu
  intro _ _ X hx
  exact spread_transfer e (hh.spread_right e P) w.common X hx

lemma EqualCase.aligned (w : EqualCase h g z f P T) (u : D ⊕ H ≃ Block B)
    {l : H} (hl : u (.inr l) = .inr ()) (hd : 0 < Fintype.card D)
    (hr : r ≤ Fintype.card D) (hs : r ≤ Fintype.card H)
    (hc : Light n 1 g (testedMoment h g f T)) :
    Light n r u (grouped g (testedMoment h g f T)) := by
  obtain ⟨e,he⟩ := align hl
  intro _ _ X hx
  by_cases h₀ : 0 < Fintype.card (Rest l)
  · exact light_of_spread u he (w.ordinary e hd h₀) X (hx.mono h.grows hr)
  have : IsEmpty (Rest l) := Fintype.card_eq_zero_iff.mp (by omega)
  have ht := Trim.rest_count l
  exact light_of_spread u he (empty_spread e hc) X (hx.mono h.grows (by omega))

end Retain

end Residual

end Subthree.Frob
