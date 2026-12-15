import Subthree.RetentionSeparation

/-! The block diagonal and full covariances define the same vector in the limiting Hilbert space, also on the null labels. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Wick
variable {H : HasMoments μ (joined y z)} {A : Type} [Fintype A] [DecidableEq A]

def independentCov (μ : ∀ i, Weights (W i)) (y : ∀ i, W i → Vec (I i))
    (z : ∀ i, W i → Vec (J i)) (E : Event W) (i : ℕ) :=
  if 0 < prob μ E then meanVec (condition μ E i) (fun w => independent (y i w) (z i w)) else 0

lemma cov_distance (H : HasMoments μ (joined y z)) (hs : Separated μ y z) (E : Event W) :
    Tendsto (fun i => dist ((Wick.cov H E).val i) (independentCov μ y z E i)) U (𝓝 0) := by
  simp only [Wick.cov,cellSeq_value,independentCov]
  by_cases hp : 0 < prob μ E
  · simp only [ite_eq_left hp]
    exact (hs.restrict hp).distance
  simp only [ite_eq_right hp,dist_self]
  exact tendsto_const_nhds

lemma independent_control (H : HasMoments μ (joined y z)) (hs : Separated μ y z)
    (E : Event W) :
    Controlled (H := Slots Bool (fun i => I i ⊕ J i)) (independentCov μ y z E) := by
  have ha := (cov_distance H hs E).add (image_norm (Wick.cov H E))
  apply (of_limit ha).mono
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (norm_nonneg _),dist_comm]
  simpa only [dist_zero_right] using
    dist_triangle (independentCov μ y z E i) ((Wick.cov H E).val i) 0

def blockCov (H : HasMoments μ (joined y z)) (hs : Separated μ y z) (E : Event W) :
    Seq (Slots Bool (fun i => I i ⊕ J i)) :=
  Ultra.Seq.mk _ (independent_control H hs E)

lemma cov_image (H : HasMoments μ (joined y z)) (hs : Separated μ y z) (E : Event W) :
    Ultra.image (Wick.cov H E) = Ultra.image (blockCov H hs E) :=
  (Ultra.image_eq _ _).mpr (cov_distance H hs E)

end Subthree.Frob.Residual.Retain
