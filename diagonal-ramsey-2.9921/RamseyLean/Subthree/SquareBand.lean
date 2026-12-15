import Subthree.SquareFeatures

/-! A spectral selection on the second tensor power. One scalar selection acts on both Gram matrices. -/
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

variable [DecidableEq I] [DecidableEq W]

structure Band (μ : Weights W) (x : W → Vec I) where
  basis : Spectrum (Quad.features μ x x) 1
  keep : ℝ → ℝ
  bit : ∀ t, keep t = 0 ∨ keep t = 1

namespace Band
variable (D : Band μ x)

def ofSet (μ : Weights W) (x : W → Vec I) (S : Set ℝ) : Band μ x := by
  classical
  exact ⟨Classical.choice (spectrum _ zero_le_one), fun t => if t ∈ S then 1 else 0,
    fun t => by split <;> simp⟩

def pick (l : I × I) := D.keep (D.basis.e l)
def value (l : I × I) := D.pick l * D.basis.e l
def mass := ∑ l, D.value l ^ 2
def coeff := D.basis.q.Q * Matrix.diagonal D.pick
def z (i : W) : Vec (I × I) := D.coeffᵀ * liftTwo x i

lemma value_nn (l : I × I) : 0 ≤ D.value l := by
  rcases D.bit (D.basis.e l) with h|h <;> simp [value,pick,h,D.basis.en]

lemma pick_sq (l : I × I) : D.pick l * D.pick l = D.pick l := by
  rcases D.bit (D.basis.e l) with h|h <;> simp [pick,h]

lemma coeff_op : Op D.coeff 1 := by
  apply Op.compose_one D.basis.q.ortho.isometry
  apply Op.diag zero_le_one
  intro l
  rcases D.bit (D.basis.e l) with h|h <;> simp [pick,h]

lemma transform :
    analysis μ D.z = Quad.features μ x x * D.coeff := by
  rw [show D.z = (fun i => D.coeffᵀ * liftTwo x i) from rfl,analysis_map,
    Matrix.transpose_transpose,lift_analysis]


end Band

end Residual

end Subthree.Frob
