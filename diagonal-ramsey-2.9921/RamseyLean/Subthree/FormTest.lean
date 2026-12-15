import Subthree.TrimThird

/-! The tensor action tested against any output vector is a single weighted sum of three linear forms. -/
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

def act (A : Matrix I (J × K) ℝ) (v : Vec J) (z : Vec K) : Vec I := A * prodVec v z

lemma analysis_entry (μ : Weights W) (x : W → Vec I) (v : Vec I) (i : W) :
    (analysis μ x * v) i () = √(μ.mass i) * ⟪v,x i⟫ := by
  rw [real_inner_comm,entries,Matrix.mul_apply,mul_sum]
  simp only [analysis,rows,Matrix.of_apply,mul_assoc]

lemma analysis_pair (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (v : Vec I) (w : Vec J) :
    ⟪analysis μ x * v,analysis μ y * w⟫ =
      μ.mean (fun i => ⟪v,x i⟫ * ⟪w,y i⟫) := by
  rw [entries,Weights.mean]
  apply sum_congr rfl
  intro i _
  rw [analysis_entry,analysis_entry,mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _)]

lemma form_test (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (u : Vec I) (v : Vec J) (w : Vec K) :
    ⟪u,act (form μ n x y z) v w⟫ =
      n*μ.mean (fun i => ⟪u,x i⟫ * (⟪v,y i⟫ * ⟪w,z i⟫)) := by
  rw [act,form,Matrix.smul_mul,real_inner_smul_right,Matrix.mul_assoc,← move_left,analysis_pair]
  simp only [productRows,prodVec,box_inner]

end Localize

end Residual

end Subthree.Frob
