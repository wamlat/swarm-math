import Subthree.SparseCriterion

/-! A failure of the remaining rank estimate gives one nonzero tensor realized by contractions of both the primitive part and the full moment. -/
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

theorem common_component (hz : Decomp h z f) (hb : 0 < Fintype.card B)
    (hc : 2 ≤ Fintype.card C) (hs : ¬ Sparse n g z) :
    ∃ P T : Test (Arr C I) (Arr C I), Budget n P ∧ Budget n T ∧
      image (applyRight g g z P) ≠ 0 ∧
      image (applyRight g g z P) = image (applyRight g g (mass A h.moments f) T) := by
  have : Nonempty B := Fintype.card_pos_iff.mp hb
  by_contra hh
  apply hs
  apply sparse_of_cuts g z h.grows
  intro P Q hm hp hq
  obtain ⟨S,hS⟩ := tested_recovery h g z f hz hm ((hq.thin h.grows).mono h.grows hc)
  exact of_not_not fun he => hh ⟨P,S.comp P,hp,hp.right S,he,hS⟩

theorem remaining_case (hz : Decomp h z f) (hl : NoPrimitive μ x (Fintype.card A - 1))
    (hb : 2 ≤ Fintype.card B) (hc : 2 ≤ Fintype.card C) (hs : ¬ Sparse n g z) :
    Fintype.card B = Fintype.card C ∧ 3 ≤ Fintype.card B ∧
    ∃ P T : Test (Arr C I) (Arr C I), Budget n P ∧ Budget n T ∧
      image (applyRight g g z P) ≠ 0 ∧
      image (applyRight g g z P) = image (applyRight g g (mass A h.moments f) T) := by
  have hu : ¬ (Fintype.card B = Fintype.card C → Fintype.card B = 2) :=
    fun he => hs (internal_rank h g z f hz hl hb hc he)
  push Not at hu
  exact ⟨hu.1,by omega,common_component h g z f hz (by omega) hc hs⟩

end Retain

end Residual

end Subthree.Frob
