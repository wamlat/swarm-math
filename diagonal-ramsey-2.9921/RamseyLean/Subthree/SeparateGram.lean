import Subthree.SeparateActions

/-! Transfer the part removed by projection from a coefficient
Gram matrix to an arbitrary product. This proof only needs closure
under separate functions and avoids selecting leading singular vectors. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable (A : Generator I J n) (B : Generator K J n)

def coefficient : Space (Mats J J) := image (Ultra.Seq.mk _ A.controlled)

theorem gram_transfer (h : ∀ z, Test n z → ⟪A.coefficient,z⟫ = 0)
    (w : Space (Mats I I)) (hw : Test n w) :
    ⟪image (A.pair A),w⟫ = 0 := by
  choose P hp he using fun i => polar_gram (A.T i)
  let D : Multiplier I J := ⟨P,1,zero_le_one,Eventually.of_forall hp⟩
  have eq : image (A.pair A) = (D.adj.right I).lift ((D.left J).lift A.coefficient) := by
    rw [coefficient,Maps.lift_image,Maps.lift_image]
    exact congrArg Ultra.image (Ultra.Seq.ext he)
  rw [eq,Multiplier.right_adjoint,Multiplier.left_adjoint]
  exact h _ (D.adj.test_left (D.adj.adj.test_right hw))

theorem product_transfer (h : ∀ z, Test n z → ⟪A.coefficient,z⟫ = 0)
    (w : Space (Mats I K)) (hw : Test n w) :
    ⟪image (A.pair B),w⟫ = 0 := by
  obtain ⟨u,rfl⟩ := representative w
  choose P hp he using fun i => polar_pairing (A.T i) (B.T i) (u.val i)
  let D : Multiplier I K := ⟨P,1,zero_le_one,Eventually.of_forall hp⟩
  have hl := image_inner (A.pair A) ((D.adj.right I).sectionMap u)
  have hr := image_inner (B.pair B) ((D.adj.left K).sectionMap u)
  have he' := le_of_tendsto_of_tendsto ((image_inner (A.pair B) u).pow 2)
    (hl.mul hr) (Eventually.of_forall he)
  have hz := A.gram_transfer h _ (D.adj.test_right hw)
  rw [Maps.lift_image] at hz
  rw [hz,zero_mul] at he'
  exact eq_zero_of_pow_eq_zero (le_antisymm he' (sq_nonneg _))

theorem separate_product (hn : Tendsto n U atTop)
    (ha : A.coefficient - project n A.coefficient ∈ separate J J) :
    image (A.pair B) - project n (image (A.pair B)) ∈ separate I K :=
  (separate_iff hn).mpr (A.product_transfer B ((separate_iff hn).mp ha))

end Generator
end Subthree.Frob
