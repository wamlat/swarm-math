import Subthree.ThreePairings

/-! The two crossed layouts are genuine algebra elements after
rescaling. The within-side layout has a negligible normalized trace cost. -/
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

lemma exact_term {F : Coeff I} {Z : ∀ i, Mats I I i}
    (hz : (fun i => (n i:ℝ) • Z i) ∈ F.carrier) : Z ∈ linearError n F := by
  refine ⟨_,hz,0,Eventually.of_forall fun i => ?_⟩
  simpa only [sub_self,zero_mul] using nuclear_zero (I i)

variable (f g : Mask W)

lemma Family.crossed (hx : Family μ n x) :
    (fun i => (n i:ℝ) • kron (covariance μ x f i) (covariance μ x g i)) ∈
      (algebra μ I n).carrier := by
  simp only [scale_kron]
  exact (hx.scaled f).member (hx.scaled g) μ

lemma Family.crossed_swap (hx : Family μ n x) :
    (fun i => (n i:ℝ) • (kron (covariance μ x f i) (covariance μ x g i) * swap (I i))) ∈
      (algebra μ I n).carrier := by
  simp only [← Matrix.smul_mul]
  exact (algebra μ I n).times (hx.crossed f g) swap_member

lemma Family.within (hx : Family μ n x) :
    (fun i => withinPair (covariance μ x f i) (covariance μ x g i)) ∈
      linearError n (algebra μ I n) := by
  have hf := image_norm (mass Bool hx.moments f)
  have hg := image_norm (mass Bool hx.moments g)
  obtain ⟨c,hc⟩ := of_limit (hf.mul hg)
  refine ⟨_,zero_coeff _,c,?_⟩
  filter_upwards [hc] with i hi
  rw [sub_zero,mul_comm c]
  apply (nuclear_smul _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (within_cost _ _).trans
  rw [covariance_norm hx.moments,covariance_norm hx.moments]
  exact (le_abs_self _).trans hi

end Quad
end Subthree.Frob
