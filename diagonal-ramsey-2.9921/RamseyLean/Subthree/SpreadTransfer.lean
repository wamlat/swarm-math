import Subthree.SpreadTests

/-! When no rows are moved to the columns only a reindexing remains. In any split one may replace the tensor by an equal limiting vector. -/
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
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

lemma spread_transfer (e : D ⊕ E ≃ B)
    (h : MatrixLight n r (fun i => spread e (mat g z i))) (he : image z = image y) :
    MatrixLight n r (fun i => spread e (mat g y i)) := by
  apply MatrixLight.transfer h
  apply ((image_eq _ _).mp he.symm).congr'
  filter_upwards with i
  rw [← spread_sub,spread_norm,dist_eq_norm,← flat_norm (glue g (I i))]
  rfl

lemma empty_spread [IsEmpty E] (e : D ⊕ E ≃ B) (h : Light n r g z) :
    MatrixLight n r (fun i => spread e (mat g z i)) := by
  let a (i : ℕ) : (D → I i) ≃ (B → I i) :=
    (Equiv.prodUnique (D → I i) (E → I i)).symm.trans (glue e (I i))
  let b (i : ℕ) := Equiv.uniqueProd (C → I i) (E → I i)
  have hu : MatrixLight n r (mat g z) := h
  intro _ _ X hx
  apply (hu.relabel a b X hx).congr'
  filter_upwards with i
  have he : (mat g z i).submatrix (a i) (b i) = spread e (mat g z i) := by
    ext j ⟨l,k⟩
    rw [Subsingleton.elim l default]
    rfl
  rw [he]

end Retain

end Residual

end Subthree.Frob
