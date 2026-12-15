import Subthree.MatrixAction

/-! Recover scalar functions from matrix columns. Coordinates at
zero-mass points are set to zero. This operation is a contraction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}

def unweight (μ : Weights W) (v : W → ℝ) (i : W) := v i / √(μ.mass i)

def functions (μ : Weights W) (X : Matrix W I ℝ) (i : W) (l : I) :=
  X i l / √(μ.mass i)

lemma unweight_sq (μ : Weights W) (v : W → ℝ) :
    μ.mean (fun i => unweight μ v i ^ 2) ≤ ∑ i, v i ^ 2 := by
  unfold Weights.mean
  apply sum_le_sum
  intro i _
  change μ.mass i * (v i/√(μ.mass i))^2 ≤ v i ^ 2
  rw [div_pow,Real.sq_sqrt (μ.nonneg _)]
  rcases (μ.nonneg i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact sq_nonneg _
  exact (mul_div_cancel₀ _ hp.ne').le

lemma unweight_mass (μ : Weights W) (v : W → ℝ) (i : W) :
    μ.mass i * unweight μ v i = √(μ.mass i) * v i := by
  rw [unweight]
  rcases (μ.nonneg i).eq_or_lt with he|hp
  · simp [← he]
  rw [← mul_div_assoc,div_eq_iff (by positivity),mul_right_comm (√_),Real.mul_self_sqrt hp.le]

lemma encode_vector (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (v : V → ℝ) (i : W) :
    ∑ y, encode μ ν R i y * v y = √(μ.mass i) * Ent.action ν R (unweight ν v) i := by
  simp only [encode,Matrix.of_apply,Ent.action,Weights.mean,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm (ν.mass _) (R _ _),unweight_mass]
  ring

lemma encode_op (hop : Weighted.Op μ ν R b) (hb : 0 ≤ b) :
    Op (encode μ ν R) (√b) := by
  apply Op.of_action (by positivity)
  intro v
  simp only [encode_vector,mul_pow,Real.sq_sqrt (μ.nonneg _),Real.sq_sqrt hb]
  exact (hop _).trans (mul_le_mul_of_nonneg_left (unweight_sq ν v) hb)

end Subthree.Frob
