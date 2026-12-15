import Subthree.PivotColumnMoments

/-! A product has the tensor product of the constants and the sum of its two linear terms. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

variable {f : ∀ i, W i → Vec (I i)} {g t : ∀ i, W i → Vec (J i)}
  {u : ∀ i, Vec (I i)} {v : ∀ i, Vec (J i)} {e : ∀ i, I i × J i ≃ L i}

structure Expansion (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (f : ∀ i, W i → Vec (I i))
    (u : ∀ i, Vec (I i)) (x : ∀ i, W i → Vec (I i)) : Prop where
  unit : ∀ i, ‖u i‖ = 1
  full : AllMoments μ f
  moments : AllMoments μ x
  linear : Fourth μ n x
  error : Columns μ n (fun i w => f i w - u i - x i w)

lemma Expansion.constant (h : Expansion μ n f u x) : AllMoments μ (fun i _ => u i) :=
  AllMoments.uniform (B := 1) (Eventually.of_forall fun i _ => (h.unit i).le) μ

lemma Expansion.centered (h : Expansion μ n f u x) : AllMoments μ (fun i w => f i w - u i) :=
  h.full.sub h.constant

lemma Expansion.op (h : Expansion μ n f u x) (hn : Tendsto n U atTop) :
    SmallOp (fun i => analysis (μ i) (fun w => f i w - u i)) :=
  h.linear.corrected hn h.error

def linearPair {I J L W : Type} (e : I × J ≃ L) (u : Vec I) (v : Vec J)
    (x : W → Vec I) (y : W → Vec J) (w : W) :=
  Tensor.box e (x w) v + Tensor.box e u (y w)

lemma product_sub {I J L W : Type} (e : I × J ≃ L) (u : Vec I) (v : Vec J)
    (f x : W → Vec I) (g y : W → Vec J) (w : W) :
    paired e f g w - Tensor.box e u v - linearPair e u v x y w =
      paired e (fun w => f w-u-x w) g w +
        paired e (fun w => u+x w) (fun w => g w-v-y w) w + paired e x y w := by
  ext
  simp only [paired,linearPair,Tensor.box,Tensor.vec,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
  ring


end Pivot

end Residual

end Subthree.Frob
