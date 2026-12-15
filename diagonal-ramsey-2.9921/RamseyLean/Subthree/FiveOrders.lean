import Subthree.EqualObstruction

/-! Equal splits of size at least three cannot occur up through order five. -/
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
lemma EqualCase.six {P T : Test (Arr C I) (Arr C I)} (e : EqualCase h g z f P T) :
    6 ≤ Fintype.card A := by
  have hs := e.split
  have ht := e.high
  rw [← Fintype.card_congr g,Fintype.card_sum]
  omega

include h

lemma Regime.extend_small {k : ℕ} (hl : NoPrimitive μ x k) (hk : k < 5) :
    NoPrimitive μ x (k+1) := by
  intro A _ _ hm ha
  by_contra hf
  have hp : NoPrimitive μ x (Fintype.card A - 1) :=
    fun _ _ _ hh hu => hl _ hh (by omega)
  obtain ⟨S,z,f,P,T,he⟩ := h.equal_case hm hp hf
  have := EqualCase.six h (Trim.labels S) z f he
  omega

theorem Regime.five : NoPrimitive μ x 5 :=
  h.extend_small (h.extend_small h.third (by decide)) (by decide)

end Retain

end Residual

end Subthree.Frob
