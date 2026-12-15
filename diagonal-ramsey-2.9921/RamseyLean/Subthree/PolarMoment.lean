import Subthree.GramMasks

/-! A polar contraction tests one side of a moment against a positive Gram matrix of lower order. -/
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

def squared (f : Mask W) : Mask W where
  f i w := (f.f i w)^2
  bound := by
    obtain ⟨M,_,hf⟩ := mask_bound f
    refine ⟨M^2,?_⟩
    filter_upwards [hf] with i hi w
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hi w).trans (le_abs_self _))

abbrev side (B : Type) := Equiv.refl (B ⊕ B)

lemma polar_moment (hm : HasMoments μ x) (g : B ⊕ C ≃ A) (f : Mask W)
    (z : Seq (Slots A I)) (i : ℕ) :
    ∃ P : Rect B C I i, Op P 1 ∧
      ⟪mat g (mass A hm f) i,mat g z i⟫^2 ≤
        |⟪mat (side B) (mass (B ⊕ B) hm (Mask.unit W)) i,mat g z i * Pᵀ⟫| *
        (‖(mass (C ⊕ C) hm (squared f)).val i‖ * ‖z.val i‖) := by
  let L := (analysis (μ i) (copiesOf B (x i)))ᵀ
  let R := masked (μ i) (copiesOf C (x i)) (f.f i)
  obtain ⟨P,hp,ht⟩ := polar_pairing L R (mat g z i)
  have he : mat g (mass A hm f) i = L*Rᵀ :=
    (reshape_moment g (μ i) (x i) (f.f i)).trans (switch_mask _ _ _ _)
  have hb : mat (side B) (mass (B ⊕ B) hm (Mask.unit W)) i = L*Lᵀ := by
    rw [show Lᵀ = analysis (μ i) (copiesOf B (x i)) from Matrix.transpose_transpose _]
    exact unit_gram _ _
  have hc : mat (side C) (mass (C ⊕ C) hm (squared f)) i = R*Rᵀ :=
    square_gram _ _ _
  refine ⟨P,hp,?_⟩
  rw [he,hb]
  apply (ht.trans (le_abs_self _)).trans
  rw [abs_mul,← hc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  rw [mat_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Op.transpose hp zero_le_one _).trans_eq (by rw [one_mul,mat_norm])

end Retain

end Residual

end Subthree.Frob
