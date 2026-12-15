import Subthree.QuadraticSlots

/-! Place two arrays on disjoint sets of coordinates. Both are
recovered by contractions, pointwise for every row. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Padded
variable [DecidableEq I]

def Extracts (x y : W → Vec I) :=
  ∃ M : Matrix I I ℝ, Op M 1 ∧ ∀ w, M * x w = y w

theorem SG.pack (hx : SG μ x n k C) (hy : SG μ y n m D)
    (hs : (k+m)*n ≤ Fintype.card I) :
    ∃ z : W → Vec I, SG μ z n (k+m) (4*(C*(1+1^2)+D*(1+1^2))) ∧
      Extracts z x ∧ Extracts z y := by
  obtain ⟨S,hS,hxS⟩ := hx.support
  obtain ⟨R,hR,hyR⟩ := hy.support
  have hc : Fintype.card (↥S ⊕ ↥R) ≤ Fintype.card I := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    rw [add_mul] at hs
    exact (add_le_add hS hR).trans hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let u : ↥S ↪ I := Function.Embedding.inl.trans e
  let v : ↥R ↪ I := Function.Embedding.inr.trans e
  have hd (i j) : v j ≠ u i := fun ht => Sum.inr_ne_inl (e.injective ht)
  have h₁ := hx.transform _ zero_le_one (place_op u) (place_support u x hS)
  have h₂ := hy.transform _ zero_le_one (place_op v) (place_support v y hR)
  refine ⟨_,h₁.add h₂,
    ⟨(place u)ᵀ,Op.transpose (place_op u) zero_le_one,?_⟩,
    ⟨(place v)ᵀ,Op.transpose (place_op v) zero_le_one,?_⟩⟩
  · intro w
    simp only [Matrix.mul_add,place_back u (x w) (hxS w),place_disjoint u v hd,add_zero]
  intro w
  simp only [Matrix.mul_add,place_back v (y w) (hyR w),
    place_disjoint v u (fun j i => (hd i j).symm),zero_add]

end Quad
end Subthree.Frob
