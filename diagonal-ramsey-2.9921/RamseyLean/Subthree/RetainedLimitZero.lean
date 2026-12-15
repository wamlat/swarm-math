import Subthree.GramTransfer

/-! Identify the retained squared norm with a single pairing in the limiting space. -/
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
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

lemma retained_limit (g : B ⊕ C ≃ A) (z : Seq (Slots A I))
    (X : Test (Arr C I) J) :
    Tendsto (fun i => ‖mat g z i * X.val i‖^2) U
      (𝓝 ⟪image z,image (applyRight g g z (X.comp X.flip))⟫) := by
  apply (mat_pair g _ _).congr'
  refine Eventually.of_forall fun i => ?_
  simp only [applied,square_right,Test.comp,Test.flip]

lemma no_retention (g : B ⊕ C ≃ A) (z : Seq (Slots A I))
    (X : Test (Arr C I) J)
    (h : ⟪image z,image (applyRight g g z (X.comp X.flip))⟫ = 0) :
    Tendsto (fun i => ‖mat g z i * X.val i‖) U (𝓝 0) := by
  have hl := retained_limit g z X
  rw [h] at hl
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

def Light (n : ℕ → ℕ) (r : ℕ) (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) :=
  ∀ {J : ℕ → Type} [∀ i, Fintype (J i)] (X : Test (Arr C I) J), Thin n r X →
    Tendsto (fun i => ‖mat g z i * X.val i‖) U (𝓝 0)

end Retain

end Residual

end Subthree.Frob
