import Subthree.ThreeFactorBounds

/-! The grouped singleton also has negligible retention. This contradicts the necessary rank failure and excludes the equal split. -/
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

lemma EqualCase.last_light (w : EqualCase h g z f P T) (e : D ⊕ Unit ≃ B) :
    Light n 1 g (testedMoment h g f T) := by
  intro J _ X hx
  obtain ⟨M,hM,hu⟩ := h.three_fourth f T D
  have ht := singleton_test h.length hM h.one_size hu (w.three_light e) X hx
  apply ht.congr'
  filter_upwards with i
  rw [← spread_norm e (mat g (testedMoment h g f T) i * X.val i),
    spread_mul,spread_tested h g f T e i]

variable [∀ i, Nonempty (I i)]

theorem EqualCase.impossible (w : EqualCase h g z f P T) : False := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by have := w.high; omega)
  let e := (Equiv.sumComm (Rest p) Unit).trans (singleIndex p)
  exact w.not_light (w.last_light e)

end Retain

end Residual

end Subthree.Frob
