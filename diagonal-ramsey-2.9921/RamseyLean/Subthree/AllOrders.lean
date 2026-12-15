import Subthree.EqualSplit

/-! Induction on the order now excludes every primitive failure. Consequently the full weighted moments lie in the closed span of pairings. -/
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
  {g : B ⊕ C ≃ A} {z : Seq (Slots A I)} {f : Mask W}
  {P T : Test (Arr C I) (Arr C I)} {r : ℕ}

variable [∀ i, Nonempty (I i)] (h : Regime μ x n d b a c)
include h

theorem Regime.all_orders (k : ℕ) : NoPrimitive μ x k := by
  induction k with
  | zero =>
    intro A _ _ ha hk
    omega
  | succ k ih =>
    intro A _ _ ha hk
    by_contra hf
    have hu : NoPrimitive μ x (Fintype.card A - 1) :=
      fun _ _ _ hm hj => ih _ hm (by omega)
    obtain ⟨S,z,f,P,T,he⟩ := h.equal_case ha hu hf
    exact he.impossible

theorem Regime.pairings (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    Captured h.moments A :=
  Tensor.pairings h.moments h.diffuse (h.all_orders (Fintype.card A)) Fintype.card_pos le_rfl

end Retain

end Residual

end Subthree.Frob
