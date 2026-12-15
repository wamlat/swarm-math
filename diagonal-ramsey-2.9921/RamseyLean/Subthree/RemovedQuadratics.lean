import Subthree.LayoutTest

/-! Close the pairing space and transfer the coefficient estimate to the part removed from each quadratic product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable [∀ i, DecidableEq (I i)]

lemma kill_coefficient (hn : Tendsto n U atTop) {A : Generator W (IJ I) n}
    (ha : A ∈ family μ I n) (z : Space (Mats (IJ I) (IJ I))) (hz : Test n z) :
    ⟪A.coefficient,z⟫ = 0 := by
  obtain ⟨x,hx,he⟩ := ha
  let F := (innerSL ℝ z).comp (flattenFour I).lift
  have hf : pairs hx.moments Four ≤ LinearMap.ker F.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨D,_,_,e,f,rfl⟩
      change ⟪z,(flattenFour I).lift (image (pairedVector hx.moments e f))⟫ = 0
      rw [real_inner_comm,hx.kill_layout hn z hz e f]
    exact F.isClosed_ker
  have ht := hf (hx.pairings hn Four (Mask.unit W))
  change ⟪z,(flattenFour I).lift (image (mass Four hx.moments (Mask.unit W)))⟫ = 0 at ht
  rw [Maps.lift_image,real_inner_comm] at ht
  have hv : (flattenFour I).sectionMap (mass Four hx.moments (Mask.unit W)) =
      Ultra.Seq.mk (gram A.T) A.controlled := by
    apply Ultra.Seq.ext
    intro i
    change _ = gram A.T i
    rw [he,flatten_gram]
  rw [hv] at ht
  exact ht

theorem removed (hn : Tendsto n U atTop)
    {A : Generator W (IJ I) n} (ha : A ∈ family μ I n) (B : Generator W (IJ I) n) :
    image (A.pair B) - project n (image (A.pair B)) ∈ separate W W := by
  apply A.separate_product B hn
  exact (separate_iff hn).mpr (kill_coefficient hn ha)

end Quad
end Subthree.Frob
