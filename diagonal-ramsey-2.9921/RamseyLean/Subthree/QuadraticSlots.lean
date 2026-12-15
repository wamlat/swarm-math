import Subthree.QuadraticFamilies

/-! Move a small set of active coordinates to any other slots.
Both the relocation and its transpose are contractions. -/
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

def inc (S : Finset I) : ↥S ↪ I := Function.Embedding.subtype _

def place {S : Finset I} (u : ↥S ↪ I) := (slot u)ᵀ * slot (inc S)

variable {S R : Finset I} (u : ↥S ↪ I)

lemma place_op : Op (place u) 1 := by
  intro L _ X
  simpa only [place,one_mul] using Op.trans
    (Op.transpose (slot_bound u) zero_le_one) zero_le_one (slot_bound (inc S)) X

omit [Fintype W] in
lemma place_support (x : W → Vec I) (hs : S.card ≤ k*n) :
    Occupies (fun w => place u * x w) n k := by
  refine ⟨univ.image u,card_image_le.trans (by simpa using hs),?_⟩
  intro w j hj
  have ht (l : ↥S) : u l ≠ j := fun h => hj (mem_image.mpr ⟨l,mem_univ _,h⟩)
  simp only [place,Matrix.mul_assoc]
  simp [Matrix.mul_apply,slot,ht]

lemma place_back (z : Vec I) (hz : ∀ j, j ∉ S → z j () = 0) :
    (place u)ᵀ * (place u * z) = z := by
  rw [place,Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc (slot u), cancel,Matrix.one_mul]
  ext j
  by_cases hj : j ∈ S
  · let l : ↥S := ⟨j,hj⟩
    change ((slot (inc S))ᵀ * (slot (inc S) * z)) ((inc S) l) () = z ((inc S) l) ()
    simp [Matrix.mul_apply,slot,(inc S).injective.eq_iff]
  have ht (l : ↥S) : inc S l ≠ j := fun h => hj (h ▸ l.property)
  simp [Matrix.mul_apply,slot,ht,hz j hj]

lemma place_disjoint (v : ↥R ↪ I) (hd : ∀ i j, v j ≠ u i) (z : Vec I) :
    (place u)ᵀ * (place v * z) = 0 := by
  have he : slot u * (slot v)ᵀ = 0 := by
    ext i j
    rw [sample]
    simp [slot,hd]
  rw [place,place,Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc (slot u), he, Matrix.zero_mul,Matrix.mul_zero]

end Quad
end Subthree.Frob
