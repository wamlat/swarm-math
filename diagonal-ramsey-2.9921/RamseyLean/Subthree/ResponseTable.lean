import Subthree.GeneratorScale

/-! Store one weighted row for each matrix. The Frobenius norm then gives the exact weighted mean-square norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : Weights V} {R : W → V → ℝ}

def display (μ : Weights W) : (W → Matrix I I ℝ) →ₗ[ℝ] Matrix W (I × I) ℝ where
  toFun T := Matrix.of fun i j => √(μ.mass i) * T i j.1 j.2
  map_add' T S := by ext; simp [mul_add]
  map_smul' c T := by ext; simp [mul_left_comm]

omit [Fintype I] in
lemma display_entry (μ : Weights W) (T : W → Matrix I I ℝ) (i : W) (j : I × I) :
    display μ T i j = √(μ.mass i) * T i j.1 j.2 := rfl

variable [DecidableEq I]

lemma display_norm (μ : Weights W) (T : W → Matrix I I ℝ) :
    ‖display μ T‖^2 = μ.mean (fun i => ‖T i‖^2) := by
  simp only [norm_square,display_entry,Weights.mean,Fintype.sum_prod_type,mul_sum,mul_pow,
    Real.sq_sqrt (μ.nonneg _)]

omit [DecidableEq I] [Fintype I] in
lemma display_features (μ : Weights W) (x : W → Vec I) :
    display μ (fun i => dyad (x i)) = features μ x x := by
  ext i j
  rw [display_entry,dyad_entry,feature_entry]

omit [DecidableEq I] [Fintype I] in
lemma scaled_features (μ : Weights W) (x : W → Vec I) (hn : 0 < n) :
    (√(n:ℝ))⁻¹ • features μ (scaleUp n x) (scaleUp n x) =
      display μ (fun i => dyad (x i)) := by
  rw [display_features]
  ext i j
  simp only [feature_entry,Matrix.smul_apply,smul_eq_mul,scaleUp]
  rw [mul_mul_mul_comm (√(√(n:ℝ))),Real.mul_self_sqrt (by positivity)]
  field_simp

end Quad
end Subthree.Frob
