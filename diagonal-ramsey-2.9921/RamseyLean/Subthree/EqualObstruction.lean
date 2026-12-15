import Subthree.InternalObstruction

/-! At the first failing order the two contractions can be chosen on an equal split with at least three labels in each half. -/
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

structure EqualCase (P T : Test (Arr C I) (Arr C I)) : Prop where
  split : Fintype.card B = Fintype.card C
  high : 3 ≤ Fintype.card B
  decomp : Decomp h z f
  lower : NoPrimitive μ x (Fintype.card A - 1)
  budget : Budget n P
  cost : Budget n T
  nonzero : image (applyRight g g z P) ≠ 0
  common : image (applyRight g g z P) = image (applyRight g g (mass A h.moments f) T)

theorem Regime.equal_case (hm : 3 ≤ Fintype.card A)
    (hl : NoPrimitive μ x (Fintype.card A - 1)) (hf : ¬ Vanish μ (same A x)) :
    ∃ (S : Finset A) (z : Seq (Slots A I)) (f : Mask W)
      (P T : Test (Arr (↥(Sᶜ)) I) (Arr (↥(Sᶜ)) I)), EqualCase h (Trim.labels S) z f P T := by
  obtain ⟨ha,z,f,hz,hn⟩ := h.failure hm hl hf
  obtain ⟨S,hs,hc,he⟩ := Decomp.internal_obstruction h z f hz ha hn
  have hu := (Trim.target_iff.mp hs).2
  obtain ⟨h₁,h₂,P,T,hp,ht,hy,hy'⟩ := remaining_case h (Trim.labels S) z f hz hl
    (by rwa [Fintype.card_coe]) (by rw [Fintype.card_coe]; omega) he
  exact ⟨S,z,f,P,T,h₁,h₂,hz,hl,hp,ht,hy,hy'⟩

end Retain

end Residual

end Subthree.Frob
