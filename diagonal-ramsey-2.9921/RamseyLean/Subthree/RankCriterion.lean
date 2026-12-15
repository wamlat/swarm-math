import Subthree.RetainedLimitZero

/-! A test retains no primitive mass if its further contractions annihilate the left Gram tensor. -/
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

structure Decomp : Prop where
  prim : Primitive (image z)
  rest : image (mass A h.moments f) - image z ∈ pairs h.moments A

lemma rank_criterion [Nonempty C] (hz : Decomp h z f)
    (X : Test (Arr C I) J) (ht : Thin n (Fintype.card B) X)
    (hg : ∀ Q : Test (Arr C I) (Arr B I),
      ⟪image (mass (B ⊕ B) h.moments (Mask.unit W)),
        image (applyRight g (side B) z ((X.comp X.flip).comp Q))⟫ = 0) :
    Tendsto (fun i => ‖mat g z i * X.val i‖) U (𝓝 0) := by
  apply no_retention
  have hh := test_perp g g z (X.comp X.flip) h hz.prim (ht.left _)
  have he := (Submodule.mem_orthogonal _ _).mp hh _ hz.rest
  rw [inner_sub_left] at he
  rw [← sub_eq_zero.mp he]
  apply gram_transfer h.moments g f
  intro Q
  rw [right_comp]
  exact hg Q

lemma light_of_capture [Nonempty C] (hz : Decomp h z f)
    (hc : Captured h.moments (B ⊕ B)) :
    Light n (Fintype.card B) g z := by
  intro J _ X ht
  apply rank_criterion h g z f hz X ht
  intro Q
  have ho := test_perp g (side B) z _ h hz.prim ((ht.left X.flip).left Q)
  exact (Submodule.mem_orthogonal _ _).mp ho _ (hc _)

end Retain

end Residual

end Subthree.Frob
