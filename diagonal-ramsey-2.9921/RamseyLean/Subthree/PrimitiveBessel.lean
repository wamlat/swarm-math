import Subthree.SlotLayouts

/-! Bessel's inequality for the factorial family of products made
from a unit primitive tensor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

variable {z : Seq (Slots A I)} (a : A)

def placed (z : Seq (Slots A I)) (p : Layout a C) :
    Space (Slots (A × C) I) := image (repeatOn (arrange a p) z)

theorem Primitive.orthonormal (hz : Primitive (image z)) (hu : ‖image z‖ = 1) :
    Orthonormal ℝ (placed (C := C) a z) := by
  constructor
  · intro p
    rw [placed,repeat_norm,hu,one_pow]
  intro p q hne
  obtain ⟨b,c,h⟩ := disagree a p q hne
  exact hz.repeated _ _ c c a b (agree a p q c) h

theorem Primitive.bessel (hz : Primitive (image z)) (hu : ‖image z‖ = 1)
    (t : Space (Slots (A × C) I)) (x : ℝ) (hx : ∀ p, ⟪placed a z p,t⟫ = x) :
    (↑(Fintype.card C).factorial : ℝ) ^ (Fintype.card A - 1) * x^2 ≤ ‖t‖^2 := by
  have h := (hz.orthonormal (C := C) a hu).sum_inner_products_le (s := univ) t
  simpa only [hx,Real.norm_eq_abs,sq_abs,sum_const,card_univ,layout_count,
    nsmul_eq_mul,Nat.cast_pow] using h

end Tensor
end Subthree.Frob
