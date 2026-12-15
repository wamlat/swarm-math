import Subthree.WickEquivalent

/-! The Gaussian model is Lipschitz in the cell covariance and belongs to the closed pairing space at every level. -/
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

def candidate (A : Type) [Fintype A] [DecidableEq A] (h : HasMoments μ x) (E : Event W) :=
  sumPairs A (cov h E)

lemma candidate_stable (A : Type) [Fintype A] [DecidableEq A]
    (hu : Uniform (h.rows Bool) M) :
    Stable (h.rows Bool) (model (candidate A h))
      (Fintype.card (Matching A) * lip M (Fintype.card (Idx A))) := by
  intro E D
  have he (T) : ‖Ultra.image (cov h T)‖ ≤ M := by
    rw [cov,cellSeq_image]
    exact hu _
  have hv := sum_bound A (he E) (he D)
  rw [cov,cellSeq_image,cellSeq_image] at hv
  exact hv

lemma candidate_mem (A : Type) [Fintype A] [DecidableEq A]
    (h : HasMoments μ x) (E : Event W) : model (candidate A h) E ∈ pairs h A := by
  rw [model,candidate,sumPairs_image]
  apply Submodule.sum_mem
  intro m _
  rw [same_image (enumeration m) (normalized_image (h.rows Bool) E)]
  exact paired_member h (enumeration m) (fun _ => normalized μ E)

lemma predict_mem (A : Type) [Fintype A] [DecidableEq A]
    (h : HasMoments μ x) (P : Level W) (f : Mask W) :
    P.predict μ (model (candidate A h)) f ∈ pairs h A :=
  Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (candidate_mem A h _))


end Wick

end Subthree.Frob
