import Subthree.RetentionDiffuse

/-! Deleting the two mixed covariance blocks costs exactly twice the mixed Gram average in squared norm. -/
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

def two (x : Vec I) := word fun _ : Bool => x

lemma two_inner (x u : Vec I) : ⟪two x,two u⟫ = ⟪x,u⟫^2 := by
  simp [two,word_inner]

def independent (y : Vec I) (z : Vec J) : Vec (Bool → I ⊕ J) :=
  two (pairVec y (0 : Vec J)) + two (pairVec (0 : Vec I) z)

def coupled (y : Vec I) (z : Vec J) := two (pairVec y z) - independent y z

lemma coupled_inner (y y' : Vec I) (z z' : Vec J) :
    ⟪coupled y z,coupled y' z'⟫ = 2 * (⟪y,y'⟫ * ⟪z,z'⟫) := by
  simp only [coupled,independent,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,two_inner,pair_inner,inner_zero_left,inner_zero_right]
  ring

lemma coupled_cost (μ : Weights W) (y : W → Vec I) (z : W → Vec J) :
    dist (meanVec μ (fun w => two (pairVec (y w) (z w))))
      (meanVec μ (fun w => independent (y w) (z w))) ^ 2 =
        2 * μ.avg (fun w v => Tensor.kernel y w v * Tensor.kernel z w v) := by
  rw [dist_eq_norm]
  have he : meanVec μ (fun w => two (pairVec (y w) (z w))) -
      meanVec μ (fun w => independent (y w) (z w)) =
      meanVec μ (fun w => coupled (y w) (z w)) := by
    simp only [meanVec,coupled,smul_sub,sum_sub_distrib]
  rw [he,mean_square]
  unfold Tensor.kernel
  simp only [coupled_inner,Weights.avg_scale]

end Subthree.Frob.Residual.Retain
