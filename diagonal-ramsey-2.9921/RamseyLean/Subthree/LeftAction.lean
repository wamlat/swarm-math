import Subthree.PolarSeparation

/-! A contraction on the left is a right test in the reversed split. All matrix comparisons descend to limiting tensors. -/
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

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable (g : B ⊕ C ≃ A) (z y : Seq (Slots A I))

def act (Y : Test (Arr B I) (Arr B I)) :=
  applyRight (reverse g) (reverse g) z Y.flip

lemma acted (Y : Test (Arr B I) (Arr B I)) (i : ℕ) :
    mat g (act g z Y) i = Y.val i * mat g z i := by
  apply Matrix.transpose_injective
  rw [← reverse_mat,act,applied,reverse_mat,Matrix.transpose_mul]
  rfl

lemma mat_dist (i : ℕ) :
    dist (z.val i) (y.val i) = ‖mat g z i - mat g y i‖ := by
  rw [dist_eq_norm,← flat_norm (glue g (I i))]
  rfl

lemma mat_eq (h : ∀ᶠ i in U, mat g z i = mat g y i) : image z = image y := by
  apply (image_eq z y).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  rw [mat_dist g,hi,sub_self,norm_zero]

lemma mat_limit :
    Tendsto (fun i => ‖mat g z i - mat g y i‖^2) U (𝓝 (dist (image z) (image y)^2)) :=
  ((image_dist z y).pow 2).congr' (Eventually.of_forall fun i => by rw [mat_dist g])

end Retain

end Residual

end Subthree.Frob
