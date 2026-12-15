import Subthree.RetentionEquivalent

/-! Common partitions with Gaussian predictions using the direct sum of the two conditional second moments. -/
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

def reference (A : Type) [Fintype A] [DecidableEq A]
    (H : HasMoments μ (joined y z)) (hs : Separated μ y z) (E : Event W) :=
  Wick.sumPairs A (blockCov H hs E)

lemma reference_val (A : Type) [Fintype A] [DecidableEq A]
    (H : HasMoments μ (joined y z)) (hs : Separated μ y z) (E : Event W) (i : ℕ) :
    (reference A H hs E).val i = Wick.gaussian A (independentCov μ y z E i) :=
  Wick.sumPairs_val A (blockCov H hs E) i

theorem reference_accurate [Nonempty A] (hg : Gaussian H L) (hs : Separated μ y z) :
    Level.Accurate μ (rowPower A (joined y z)) L (reference A H hs) := by
  apply equivalent_prediction (H.rows A) (hg.finite A)
  funext E
  exact sumPairs_congr A (cov_image H hs E)

theorem independent_partitions (hy : HasMoments μ y) (hz : HasMoments μ z)
    (hd : Diffuse μ y) (he : Diffuse μ z) (hu : Growth μ y 1) (hv : Growth μ z 1)
    (hs : Separated μ y z) (P : Level W) :
    ∃ L : ℕ → Level W, (∀ l, (L l).Finer P) ∧ (∀ {k l}, k ≤ l → (L l).Finer (L k)) ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      Level.Accurate μ (rowPower A (joined y z)) L
        (reference A (joined_moments hy hz) hs) := by
  obtain ⟨L,hp,hg⟩ := joined_partitions hy hz hd he hu hv P
  exact ⟨L,hp,hg.nested,fun _ _ _ _ => reference_accurate hg hs⟩

end Subthree.Frob.Residual.Retain
