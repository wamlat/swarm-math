import Subthree.PivotProductStep

/-! Write the independent row factors as column vectors with square-root weights. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

def column (μ : Weights W) (f : W → V → ℝ) (v : V) : Vec W :=
  Tensor.vec fun w => √(μ.mass w) * f w v

def base (μ : Weights W) : Vec W := Tensor.vec fun w => √(μ.mass w)

lemma base_unit (μ : Weights W) : ‖base μ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,squares]
  simp only [base,Tensor.vec,Matrix.of_apply,Real.sq_sqrt (μ.nonneg _),μ.total,one_pow]

omit [Fintype V] in
lemma column_sq (μ : Weights W) (f : W → V → ℝ) (v : V) :
    ‖column μ f v‖^2 = μ.mean (fun w => f w v ^ 2) := by
  simp only [squares,column,Tensor.vec,Matrix.of_apply,mul_pow,Real.sq_sqrt (μ.nonneg _),
    Weights.mean]

lemma column_analysis (μ : Weights W) (ν : Weights V) (f : W → V → ℝ) :
    analysis ν (column μ f) = (encode μ ν f)ᵀ := by
  ext v w
  simp only [analysis,rows,column,Tensor.vec,encode,Matrix.transpose_apply,Matrix.of_apply]
  ring

omit [Fintype V] in
lemma column_sub (μ : Weights W) (f g : W → V → ℝ) (v : V) :
    column μ (fun w y => f w y - g w y) v = column μ f v - column μ g v := by
  ext
  simp [column,Tensor.vec,mul_sub]

omit [Fintype V] in
lemma column_one (μ : Weights W) (v : V) :
    column μ (fun _ _ => 1) v = base μ := by
  ext
  simp [column,base,Tensor.vec]


end Pivot

end Residual

end Subthree.Frob
