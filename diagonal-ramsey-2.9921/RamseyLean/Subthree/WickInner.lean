import Subthree.GraphWick

/-! The contraction between two Gaussian moment tensors is the number of pairings times a power of the covariance pairing. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

theorem wick_inner (A : Type) [Fintype A] [DecidableEq A]
    (hv : Primitive (Ultra.image v)) (hz : ∀ i, Symmetric (z.val i)) :
    ⟪Ultra.image (sumPairs A v),Ultra.image (sumPairs A z)⟫ =
      (Fintype.card (Matching A) : ℝ) * ⟪Ultra.image v,Ultra.image z⟫ ^ (Fintype.card A / 2) := by
  rw [sumPairs_image A v,sum_inner]
  have he (m : Matching A) : ⟪Ultra.image (repeatOn (enumeration m) v),
      Ultra.image (sumPairs A z)⟫ = ⟪Ultra.image v,Ultra.image z⟫ ^ (Fintype.card A / 2) := by
    have hq := contraction (enumeration m) (fun _ => v) (fun _ => hv) hz
    rw [prod_const,card_univ,Fintype.card_fin] at hq
    exact hq
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem candidate_inner (A : Type) [Fintype A] [DecidableEq A]
    (h : HasMoments μ x) (hd : Diffuse μ x) (E F : Event W) :
    ⟪model (candidate A h) E,model (candidate A h) F⟫ =
      (Fintype.card (Matching A) : ℝ) *
        ⟪average (h.rows Bool) E,average (h.rows Bool) F⟫ ^ (Fintype.card A / 2) := by
  have hv : Primitive (Ultra.image (cov h E)) := by
    rw [cov,cellSeq_image]
    exact primitive_average h hd E
  have he := wick_inner A hv (cov_symmetric h F)
  simp only [cov,cellSeq_image] at he
  exact he


end Wick

end Subthree.Frob
