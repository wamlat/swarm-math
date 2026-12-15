import Subthree.CutLabels

/-! Eventual decay for arbitrary sequences of left tests implies one simultaneous bound for all finite tests. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Trim
open Retain Slots
open scoped Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable [∀ i, Nonempty (I i)] {S T : Finset A} {z y m : Seq (Tensor.Slots A I)}
  {H₀ ξ τ : ℝ}

lemma uniform_retention (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (he : 0 < ε)
    (hu : ∀ {J : ℕ → Type} [∀ i, Fintype (J i)] (X : Retain.Test J (Arr ↥S I)),
      (∀ i, ‖X.val i‖ ≤ r i) → Tendsto (fun i => ‖X.val i * cut S (z.val i)‖) U (𝓝 0)) :
    ∀ᶠ i in U, Small S (z.val i) (r i) ε := by
  choose K inst X hx hn hh using fun i => detection (z.val i) S (hr i) ε
  let P : Retain.Test K (Arr ↥S I) := ⟨X,Eventually.of_forall hx⟩
  filter_upwards [(hu P hn).eventually (gt_mem_nhds he)] with i hi
  intro _ _ F hf hn
  by_contra hc
  exact (hh i (fun h => hc (h F hf hn))).not_ge hi.le

lemma left_test_limit (X : Retain.Test J (Arr ↥S I)) (h :
    Tendsto (fun i => ‖mat (Retain.reverse (labels S)) z i * X.flip.val i‖) U (𝓝 0)) :
    Tendsto (fun i => ‖X.val i * cut S (z.val i)‖) U (𝓝 0) := by
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [reverse_mat,Retain.Test.flip,← Matrix.transpose_mul,Matrix.frobenius_norm_transpose]
  rw [mat,labels_glue,cut]

lemma sparse_uniform (h : Sparse n (labels S) z) (he : 0 < ε) :
    ∀ᶠ i in U, Small S (z.val i) (n i) ε := by
  apply uniform_retention _ (fun _ => Nat.cast_nonneg _) he
  intro J _ X hx
  apply left_test_limit X
  apply Sparse.turn h
  refine ⟨1,zero_lt_one,Eventually.of_forall fun i => ?_⟩
  rw [one_mul,Retain.Test.flip,Matrix.frobenius_norm_transpose]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

end Trim

end Residual

end Subthree.Frob
