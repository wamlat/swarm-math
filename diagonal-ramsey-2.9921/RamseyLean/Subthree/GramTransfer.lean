import Subthree.PolarMoment

/-! Orthogonality of the left Gram matrix to all right contractions forces the moment pairing to vanish. -/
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

lemma gram_transfer (hm : HasMoments μ x) (g : B ⊕ C ≃ A) (f : Mask W)
    (z : Seq (Slots A I))
    (h : ∀ P : Test (Arr C I) (Arr B I),
      ⟪image (mass (B ⊕ B) hm (Mask.unit W)),image (applyRight g (side B) z P)⟫ = 0) :
    ⟪image (mass A hm f),image z⟫ = 0 := by
  choose P hp he using polar_moment hm g f z
  let Q : Test (Arr B I) (Arr C I) := ⟨P,Eventually.of_forall hp⟩
  have hs := mat_pair (side B) (mass (B ⊕ B) hm (Mask.unit W)) (applyRight g (side B) z Q.flip)
  rw [h] at hs
  have hl := (image_norm (mass (C ⊕ C) hm (squared f))).mul (image_norm z)
  have ht := hs.abs.mul hl
  rw [abs_zero,zero_mul] at ht
  apply sq_zero
  apply le_of_tendsto_of_tendsto' ((mat_pair g (mass A hm f) z).pow 2) ht
  intro i
  simp only [applied]
  exact he i

lemma right_comp {W₀ : Type} [Fintype W₀] [DecidableEq W₀] (g : B ⊕ C ≃ A) (k : B ⊕ D ≃ E) (l : B ⊕ H ≃ W₀)
    (z : Seq (Slots A I)) (X : Test (Arr C I) (Arr D I))
    (Y : Test (Arr D I) (Arr H I)) :
    applyRight k l (applyRight g k z X) Y = applyRight g l z (X.comp Y) := by
  apply Ultra.Seq.ext
  intro i
  change fold (glue l (I i)) (mat k (applyRight g k z X) i * Y.val i) =
    fold _ (mat g z i * (X.val i * Y.val i))
  rw [applied,Matrix.mul_assoc]

end Retain

end Residual

end Subthree.Frob
