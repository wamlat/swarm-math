import Subthree.AverageBill

/-! Testing the j-th power of a quadratic form uses a single tensor product on the space of matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

def lifted (x : Vec I) := vectorize (x * xᵀ)

lemma lifted_inner (x y : Vec I) : ⟪lifted x,lifted y⟫ = ⟪x,y⟫^2 := by
  rw [← flat_inner (Equiv.refl (I × I)),pow_two]
  exact dyad_inner x x y y

lemma lifted_form (x : Vec I) (M : Matrix I I ℝ) :
    ⟪vectorize M,lifted x⟫ = ⟪x,M*x⟫ := by
  rw [← flat_inner (Equiv.refl (I × I))]
  change ⟪M,x*xᵀ⟫ = _
  rw [real_inner_comm,move_right,Matrix.transpose_transpose]

def powerRows (x : W → Vec I) (j : ℕ) (i : W) := tensorPower j (lifted (x i))

def reacted (μ : Weights W) (R : W → V → ℝ) (x : W → Vec I) (j : ℕ) (y : V) :=
  moment μ (powerRows x j) (fun i => R i y)

omit [Fintype V] in
lemma reacted_test (μ : Weights W) (R : W → V → ℝ) (x : W → Vec I) (j : ℕ)
    (y : V) (M : Matrix I I ℝ) :
    |μ.mean (fun i => R i y * ⟪x i,M*x i⟫^j)| ≤ ‖M‖^j * ‖reacted μ R x j y‖ := by
  have he := norm_inner_le_norm (𝕜 := ℝ) (tensorPower j (vectorize M)) (reacted μ R x j y)
  rw [Real.norm_eq_abs,power_norm,vectorize_norm,reacted,moment_test] at he
  simpa only [reacted,powerRows,power_scalar,lifted_form] using he

lemma reacted_square (μ : Weights W) (ν : Weights V) (R : W → V → ℝ)
    (x : W → Vec I) (j : ℕ) :
    ν.mean (fun y => ‖reacted μ R x j y‖^2) = μ.avg (fun i v =>
      Weighted.comp ν R (Weighted.flip R) i v * (⟪x i,x v⟫^2)^j) := by
  simp only [reacted,moment_square,kernel,powerRows,power_scalar,lifted_inner,Weights.avg_rows]
  rw [ν.mean_comm μ (fun y i => μ.mean (fun v => R i y * R v y * (⟪x i,x v⟫^2)^j))]
  apply congrArg μ.mean
  funext i
  rw [ν.mean_comm μ (fun y v => R i y * R v y * (⟪x i,x v⟫^2)^j)]
  simp only [Weights.mean_right,Weighted.comp,Weighted.flip]

end Quad
end Subthree.Frob
