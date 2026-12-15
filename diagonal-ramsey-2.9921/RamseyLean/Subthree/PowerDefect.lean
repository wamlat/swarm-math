import Subthree.PowerResponse

/-! One error term controls all powers of degree at least two. -/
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

def defect (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (x : W → Vec I) :=
  √(μ.avg fun i v => |Weighted.comp ν R (Weighted.flip R) i v| * ⟪x i,x v⟫^4)

lemma defect_square (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (x : W → Vec I) :
    (defect μ ν R x)^2 =
      μ.avg (fun i v => |Weighted.comp ν R (Weighted.flip R) i v| * ⟪x i,x v⟫^4) :=
  Real.sq_sqrt (by rw [Weights.avg_rows]; exact μ.mean_nonneg fun _ => μ.mean_nonneg fun _ => by positivity)

lemma power_factor {c z : ℝ} (ha : 1 ≤ A) (hz : |z| ≤ A^2) {j : ℕ} (hj : 2 ≤ j) :
    c * (z^2)^j ≤ ((A^2)^j)^2 * (|c| * z^4) := by
  have hu : (z^2)^(j-2) ≤ ((A^2)^j)^2 := by
    rw [← sq_abs,pow_right_comm]
    apply pow_le_pow_left₀ (by positivity)
    apply (pow_le_pow_left₀ (abs_nonneg z) hz _).trans
    exact pow_le_pow_right₀ (one_le_pow₀ ha) (Nat.sub_le _ _)
  have he : (z^2)^j = (z^2)^(j-2)*z^4 := by
    rw [show z^4 = (z^2)^2 by ring,← pow_add,Nat.sub_add_cancel hj]
  rw [he,mul_left_comm c]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self c)
    (by positivity : 0 ≤ z^4)) (by positivity : 0 ≤ (z^2)^(j-2))).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))

lemma Fit.defect_bound (h : Fit μ x n A B) (ha : 1 ≤ A) (ν : Weights V)
    (R : W → V → ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ν.mean (fun y => ‖reacted μ R x j y‖^2) ≤ ((A^2)^j * defect μ ν R x)^2 := by
  rw [reacted_square,mul_pow,defect_square,← Weights.avg_scale]
  apply μ.avg_mono
  intro i v
  refine power_factor ha ?_ hj
  rw [← Real.norm_eq_abs,pow_two]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (h.length i) (h.length v) (norm_nonneg _) (zero_le_one.trans ha))

end Quad
end Subthree.Frob
