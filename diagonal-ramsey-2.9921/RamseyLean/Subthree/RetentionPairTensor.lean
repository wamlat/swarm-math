import Subthree.RetentionBlockMap

/-! Identify the two-slot reference vector with the block diagonal matrix of conditional second moments. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}

def pairTensor (P : Matrix I I ℝ) : Vec (Bool → I) :=
  Tensor.vec fun t => P (t true) (t false)

omit [Fintype I] [Fintype J] in
lemma independent_mean (μ : Weights W) (y : W → Vec I) (z : W → Vec J) :
    meanVec μ (fun w => independent (y w) (z w)) =
      pairTensor (diagonalMap (Quad.cov μ y (fun _ => 1)) (Quad.cov μ z (fun _ => 1))) := by
  ext t
  simp only [meanVec,independent,two,word,Tensor.vec,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Matrix.of_apply,Fintype.prod_bool,pairTensor,diagonalMap]
  have hl (u : Vec I) (v : Vec J) (a : I) : pairVec u v (.inl a) () = u a () := rfl
  have hr (u : Vec I) (v : Vec J) (a : J) : pairVec u v (.inr a) () = v a () := rfl
  cases ha : t true <;> cases hb : t false <;>
    simp [hl,hr,Quad.cov_entry,Weights.mean]

lemma independent_map (M : Matrix I I ℝ) (N : Matrix J J ℝ)
    (μ : Weights W) (y : W → Vec I) (z : W → Vec J) :
    amplify Bool (diagonalMap M N) * meanVec μ (fun w => independent (y w) (z w)) =
      pairTensor (diagonalMap (Quad.cov μ (fun w => M * y w) (fun _ => 1))
        (Quad.cov μ (fun w => N * z w) (fun _ => 1))) := by
  rw [← independent_mean]
  simp only [meanVec,Matrix.mul_sum,Matrix.mul_smul,independent_transform]

end Subthree.Frob.Residual.Retain
