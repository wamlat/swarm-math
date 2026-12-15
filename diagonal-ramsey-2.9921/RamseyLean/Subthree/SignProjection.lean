import Subthree.SingletonRanks

/-! Separate the positive and negative spectral subspaces of a symmetric difference. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {H G P : Matrix J J ℝ} {F : Matrix I J ℝ}

lemma axes_positive [DecidableEq J] (u : Axes J) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (u.mat v).PosSemidef := by
  have hd := Matrix.posSemidef_diagonal_iff.mpr hv
  simpa only [Axes.mat,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same u.Q

lemma sign_projection [DecidableEq J] (h : Hᵀ = H) :
    ∃ P : Matrix J J ℝ, IsProj P ∧ (H*P).PosSemidef ∧ ((-H)*(1-P)).PosSemidef := by
  obtain ⟨u,v,rfl⟩ := axes H h
  let w := fun j => if 0 < v j then (1:ℝ) else 0
  refine ⟨u.mat w,⟨u.symm _,?_⟩,?_,?_⟩
  · rw [← u.mul]
    congr 1
    funext j
    unfold w
    split <;> simp
  · rw [← u.mul]
    apply axes_positive
    intro j
    unfold w
    split <;> simp
    linarith
  rw [Matrix.neg_mul,← u.one,← u.sub,← u.mul,← zero_sub (u.mat _)]
  have hz : u.mat (fun _ => 0) = 0 := by simp [Axes.mat]
  rw [← hz,← u.sub]
  apply axes_positive
  intro j
  unfold w
  split <;> simp
  linarith

end Retain

end Residual

end Subthree.Frob
