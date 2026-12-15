import Subthree.MatchingCuts

/-! Use the pairing dichotomy in the reversed orientation to eliminate the unwanted moment terms from a matching cut. -/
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

variable {P : Test (Arr C I) (Arr C I)} {Q : Test (Arr B I) (Arr B I)}

theorem tested_orthogonal [Nonempty B] (hz : Decomp h z f) (hm : Match g z P Q)
    (hq : Thin n (Fintype.card C) Q) (L : Test (Arr B I) (Arr B I)) :
    ⟪image (act g (applyRight g g z P) L),
      image (mass A h.moments f) - image (applyRight g g z P)⟫ = 0 := by
  have hh := test_perp (reverse g) (reverse g) z (Q.flip.comp L.flip) h hz.prim
    (hq.flip.left L.flip)
  rw [← hm.left L] at hh
  have he := (Submodule.mem_orthogonal' _ _).mp hh _ hz.rest
  rw [inner_sub_right,real_inner_comm (image (applyRight g g z P)),test_adjoint,hm.right,
    real_inner_comm (image (act g (applyRight g g z P) L))]
  rwa [inner_sub_right] at he

theorem tested_recovery [Nonempty B] (hz : Decomp h z f) (hm : Match g z P Q)
    (hq : Thin n (Fintype.card C) Q) :
    ∃ S : Test (Arr C I) (Arr C I),
      image (applyRight g g z P) = image (applyRight g g (mass A h.moments f) (S.comp P)) := by
  obtain ⟨S,hS⟩ := recover g _ _ (tested_orthogonal h g z f hz hm hq)
  refine ⟨S,?_⟩
  have hh := right_respects g _ _ P hS
  rwa [hm.fixed,right_comp] at hh

end Retain

end Residual

end Subthree.Frob
