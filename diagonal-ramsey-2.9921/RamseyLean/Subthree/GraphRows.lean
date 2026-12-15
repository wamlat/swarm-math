import Subthree.GramExponential

/-! The weighted Euclidean realization of the full graph rows, with zero mass coordinates included. -/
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

def raw (ν : Weights V) (T : W → V → ℝ) (r : ℝ) (i : W) : Vec V :=
  Tensor.vec fun y => √(ν.mass y)*T i y/√r

omit [Fintype W] in
lemma raw_gram (ν : Weights V) (T : W → V → ℝ) (hr : 0 ≤ r) :
    kernel (raw ν T r) = Weighted.gram ν T r := by
  funext i j
  rw [kernel,entries,Weighted.gram_eq,Weights.mean,sum_div]
  apply sum_congr rfl
  intro y _
  simp only [raw,Tensor.vec,Matrix.of_apply,div_mul_div_comm,Real.mul_self_sqrt hr,
    mul_mul_mul_comm (√(ν.mass _)) _ (√(ν.mass _)),Real.mul_self_sqrt (ν.nonneg _)]

omit [Fintype W] in
lemma raw_test (ν : Weights V) (T : W → V → ℝ) (r : ℝ) (i : W) (v : Vec V) :
    ⟪raw ν T r i,v⟫ = Ent.action ν T (unweight ν (fun y => v y ())) i / √r := by
  rw [entries,Ent.action,Weights.mean,sum_div]
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm (ν.mass _) (T _ _),unweight_mass]
  simp only [raw,Tensor.vec,Matrix.of_apply]
  ring

lemma raw_variance (ho : Weighted.Op μ ν T b) (hb : 0 ≤ b) (hr : 0 < r) (v : Vec V) :
    μ.mean (fun i => ⟪raw ν T r i,v⟫^2) ≤ b/r * ‖v‖^2 := by
  simp only [raw_test,div_pow,Real.sq_sqrt hr.le]
  simp only [div_eq_mul_inv,Weights.mean_right,squares]
  have hh := (ho (unweight ν (fun y => v y ()))).trans
    (mul_le_mul_of_nonneg_left (unweight_sq ν _) hb)
  rw [mul_right_comm b]
  exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hr.le)


end Residual

end Subthree.Frob
