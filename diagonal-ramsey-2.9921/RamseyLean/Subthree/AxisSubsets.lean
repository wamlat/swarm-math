import Subthree.HighWeights

/-! Projection onto an arbitrary subset of a diagonalizing basis. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable [DecidableEq I] {u₀ : Axes I} {e : I → ℝ} {s₀ : Finset I}
  {φ : Matrix I I ℝ →ₗ[ℝ] ℝ}

def axisMap (u : Axes I) : (I → ℝ) →ₗ[ℝ] Matrix I I ℝ where
  toFun := u.mat
  map_add' := u.add
  map_smul' := u.smul

def indicator (s : Finset I) (i : I) : ℝ := if i ∈ s then 1 else 0

def plane (u : Axes I) (s : Finset I) := u.mat (indicator s)

lemma plane_proj (u : Axes I) (s : Finset I) : IsProj (plane u s) := by
  refine ⟨u.symm _,?_⟩
  unfold plane
  rw [← u.mul]
  apply congrArg u.mat
  funext i
  unfold indicator
  split <;> simp

lemma plane_size (u : Axes I) (s : Finset I) : (plane u s).trace = s.card := by
  rw [plane,u.trace]
  simp [indicator]

lemma plane_sum (u : Axes I) (s : Finset I) :
    plane u s = ∑ i ∈ s, plane u {i} := by
  have he : indicator s = ∑ i ∈ s, indicator {i} := by
    funext i
    simp [indicator,Finset.sum_apply]
  change axisMap u (indicator s) = ∑ i ∈ s, axisMap u (indicator {i})
  rw [he,map_sum]

lemma axis_sum (u : Axes I) (e : I → ℝ) :
    u.mat e = ∑ i, e i • plane u {i} := by
  have he : e = ∑ i, e i • indicator ({i} : Finset I) := by
    funext i
    simp [indicator,Finset.sum_apply]
  change axisMap u e = ∑ i, e i • axisMap u (indicator {i})
  conv_lhs => rw [he,map_sum]
  simp only [map_smul]


end Middle

end Localize

end Residual

end Subthree.Frob
