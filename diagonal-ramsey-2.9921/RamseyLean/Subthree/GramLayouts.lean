import Subthree.RemainderTests

/-! A crossed layout is a bounded operator after scaling, while a within-side layout is an actual rank-one element. -/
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

lemma scaled_ops [∀ i, DecidableEq (I i)] {Z : Seq (Mats I I)} {F : Coeff I}
    (hn : Tendsto n U atTop)
    (hm : (fun i => (n i:ℝ) • Z.val i) ∈ F.carrier) :
    image Z ∈ ops n I I := by
  obtain ⟨c,hc,h⟩ := F.bounded _ hm
  refine ⟨c,hc,Z,rfl,?_⟩
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have hp' : 0 < (n i:ℝ) := by exact_mod_cast hp
  intro K _ Y
  have ht := Op.smul hi (n i:ℝ)⁻¹ Y
  rwa [inv_smul_smul₀ hp'.ne',abs_of_pos (inv_pos.mpr hp'),← div_eq_inv_mul] at ht

def covVector (h : HasMoments μ x) (f : Mask W) : VectorSpace (IJ I) :=
  Ultra.Seq.mk (H := Mats (IJ I) ScalarIndex)
    (fun i => vectorize (covariance μ x f i)) (by
      apply of_limit
      simp only [vectorize_norm,covariance_norm h]
      exact image_norm (mass Bool h f))

lemma within_rank (h : HasMoments μ x) (f g : Mask W)
    (Z : Seq (Mats (IJ I) (IJ I)))
    (he : Z.val = fun i => withinPair (covariance μ x f i) (covariance μ x g i)) :
    image Z = rankOne (covVector h f) (covVector h g) := by
  apply congrArg Ultra.image
  exact Ultra.Seq.ext (congrFun he)

end Quad
end Subthree.Frob
