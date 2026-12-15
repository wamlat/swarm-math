import Subthree.OrdinaryRanks

/-! The singleton of the whole grouped input is the only additional estimate needed for a contradiction. -/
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

lemma EqualCase.rank (w : EqualCase h g z f P T) (u : D ⊕ H ≃ Block B)
    (hr : 0 < r) (hd : r ≤ Fintype.card D) (he : r ≤ Fintype.card H)
    (hc : Light n 1 g (testedMoment h g f T)) :
    Light n r u (grouped g (testedMoment h g f T)) := by
  intro _ _ X hx
  obtain ⟨i|i,hi⟩ := u.surjective (.inr ())
  · have hy : Light n r (reverse u) (grouped g (testedMoment h g f T)) :=
      w.aligned (reverse u) (l := i) hi (hr.trans_le he) he hd hc
    have hh : Light n r (reverse (reverse u)) (grouped g (testedMoment h g f T)) :=
      Light.turn hy
    rw [twice] at hh
    exact hh X hx
  exact w.aligned u hi (hr.trans_le hd) hd he hc X hx

lemma EqualCase.target (w : EqualCase h g z f P T) (S : Finset (Block B))
    (hs : S ∈ Trim.targets (Block B)) (hc : Light n 1 g (testedMoment h g f T)) :
    Light n S.card (Trim.labels S) (grouped g (testedMoment h g f T)) := by
  obtain ⟨hp,hq⟩ := Trim.target_iff.mp hs
  intro _ _ X hx
  exact w.rank (Trim.labels S) (card_pos.mpr hp) (by rw [Fintype.card_coe])
    (by rwa [Fintype.card_coe]) hc X hx

variable [∀ i, Nonempty (I i)]

theorem EqualCase.not_light (w : EqualCase h g z f P T) :
    ¬ Light n 1 g (testedMoment h g f T) := by
  intro hc
  apply EqualCase.no_ranks h g z f w
  constructor
  · intro S hs ht J _ X hx
    rw [← ht] at hx
    exact w.target S hs hc X hx
  intro S hs ht J _ X hx
  exact Light.sparse (w.target S hs hc) h.grows ht X hx

end Retain

end Residual

end Subthree.Frob
