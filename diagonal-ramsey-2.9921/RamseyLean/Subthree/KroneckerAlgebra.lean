import Subthree.SupportedMultiplier

/-! Products of two supported symmetric multipliers belong to the
coefficient algebra. The single-slot operators can be different. -/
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

structure Single (n : ℕ → ℕ) (M : ∀ i, Mats I I i) : Prop where
  symm : ∀ i, (M i)ᵀ = M i
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U, Op (M i) c
  support : ∃ k : ℕ, ∀ᶠ i in U, Supported (M i) (n i) k

variable {M N : ∀ i, Mats I I i}

lemma Single.carries (h : Single n M) (hx : Family μ n x) :
    Family μ n (fun i w => M i * x i w) := by
  obtain ⟨c,hc,ho⟩ := h.bound
  obtain ⟨k,hk⟩ := h.support
  exact hx.transform M hc ho (hk.mono fun i hi => hi.image (x i))

lemma Single.moves (h : Single n M) (g : Single n N) (μ : ∀ i, Weights (W i)) :
    Moves μ n (fun i => kron (M i) (N i)) := by
  apply moves_of_products
  intro x y hx hy
  have he : act (fun i => kron (M i) (N i)) (matrix μ x y) =
      matrix μ (fun i w => M i * x i w) (fun i w => N i * y i w) := by
    funext i
    simpa only [act,matrix,kron_transpose,h.symm,g.symm] using
      features_map (μ i) (x i) (y i) (M i) (N i)
  rw [he]
  exact mixed_mem (h.carries hx) (g.carries hy)

variable [∀ i, DecidableEq (I i)]

lemma Single.member (h : Single n M) (g : Single n N) (μ : ∀ i, Weights (W i)) :
    (fun i => kron (M i) (N i)) ∈ (algebra μ I n).carrier := by
  obtain ⟨c,hc,hu⟩ := h.bound
  obtain ⟨d,hd,hv⟩ := g.bound
  refine ⟨h.moves g μ,?_,c*d,mul_nonneg hc hd,
    (hu.and hv).mono fun _ hi => kron_op hi.1 hi.2 hc hd⟩
  simpa only [kron_transpose,h.symm,g.symm] using h.moves g μ

lemma mask_single {S : ∀ i, Finset (I i)} {k : ℕ}
    (h : ∀ᶠ i in U, (S i).card ≤ k*n i) : Single n (fun i => maskOn (S i)) :=
  ⟨fun _ => Matrix.diagonal_transpose _,⟨1,zero_le_one,Eventually.of_forall fun i =>
    mask_op (S i)⟩,⟨k,h.mono fun _ hi => mask_support hi⟩⟩

end Quad
end Subthree.Frob
