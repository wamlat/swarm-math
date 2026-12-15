import Subthree.SwapSlots

/-! Both the coordinate swap and the exact support projection are
in the algebra used for the trace estimate. -/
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

lemma swap_moves : Moves μ n (fun i => swap (I i)) := by
  apply moves_of_products
  intro x y hx hy
  have he : act (fun i => swap (I i)) (matrix μ x y) = matrix μ y x :=
    funext fun i => swap_features (μ i) (x i) (y i)
  rw [he]
  exact mixed_mem hy hx

lemma swap_member : (fun i => swap (I i)) ∈ (algebra μ I n).carrier := by
  refine ⟨swap_moves,?_,1,zero_le_one,Eventually.of_forall fun _ => swap_op⟩
  simpa only [swap_symm] using swap_moves (μ := μ) (n := n) (I := I)

lemma Family.projection (hx : Family μ n x) :
    ∃ (k : ℕ) (P : CoeffSeq I), P ∈ (algebra μ I n).carrier ∧
      ∀ᶠ i in U, matrix μ x x i * P i = matrix μ x x i ∧
        Op (P i) 1 ∧ ‖P i‖ ≤ (k:ℝ) * n i := by
  obtain ⟨k,C,hk⟩ := hx
  obtain ⟨S,hs⟩ := witnesses (hk.mono fun _ hi => hi.support)
  have h := mask_single (hs.mono fun _ hi => hi.1)
  refine ⟨k,fun i => support (S i),?_,?_⟩
  · simpa only [support_kron] using h.member h μ
  filter_upwards [hs] with i hi
  refine ⟨row_support _ _ hi.2,?_,?_⟩
  · rw [support_kron]
    intro L _ X
    simpa only [one_mul] using kron_op (mask_op (S i)) (mask_op (S i))
      zero_le_one zero_le_one X
  rw [support_norm]
  exact_mod_cast hi.1

end Quad
end Subthree.Frob
