import Subthree.MixedFlattening

/-! Grouping is norm preserving at each index and after passage to the limit. The contracted moment has an explicit formula. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping
variable [∀ i, Nonempty (I i)] (h : Regime μ x n d b a c)
  (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

abbrev Ambient (C : Type) (I : ℕ → Type) (i : ℕ) := Ground C (I i)

def grouped : Seq (Slots (Block B) (Ambient C I)) :=
  Ultra.Seq.mk (H := Slots (Block B) (Ambient C I))
    (fun i => Grouping.pack g (z.val i)) (by
      obtain ⟨M,hm⟩ := z.controlled.bound
      apply Controlled.of_bound (C := M)
      filter_upwards [hm] with i hi
      rwa [pack_norm])

omit [∀ i, Nonempty (I i)] in
lemma grouped_length : ‖image (grouped g z)‖ = ‖image z‖ := by
  apply tendsto_nhds_unique (image_norm _)
  apply (image_norm z).congr'
  exact Eventually.of_forall fun i => (pack_norm g (z.val i)).symm

omit [∀ i, Nonempty (I i)] in
lemma compressed_moment (T : Test (Arr C I) (Arr C I)) (i : ℕ) :
    (applyRight g g (mass A h.moments f) T).val i =
      mixed g (μ i) (x i) (compressed (x i) (T.val i) (f.f i)) := by
  change fold (glue g (I i)) (mat g (mass A h.moments f) i * T.val i) = _
  rw [← fold_flat (glue g (I i)) (mixed _ _ _ _),compressed_flat]
  rfl

end Retain

end Residual

end Subthree.Frob
