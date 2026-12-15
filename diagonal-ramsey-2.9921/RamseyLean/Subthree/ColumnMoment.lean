import Subthree.FamilyAction

/-! The response vector of a column is a weighted row moment and a linear image of the dual row. -/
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

def response (μ : Weights W) (x : W → Vec I) (T : W → V → ℝ) (y : V) :=
  moment μ x (fun i => T i y)

omit [Fintype V] [Fintype I] in
lemma response_entry (μ : Weights W) (x : W → Vec I) (T : W → V → ℝ)
    (y : V) (l : I) :
    response μ x T y l () = μ.mean (fun i => T i y * x i l ()) := by
  simp only [response,moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Weights.mean]

omit [Fintype V] in
lemma response_kernel (μ : Weights W) (x : W → Vec I) (T : W → V → ℝ)
    (y : V) (i : W) :
    ⟪x i,response μ x T y⟫ = Weighted.comp μ (kernel x) T i y := by
  rw [response,moment_test,Weighted.comp]
  simp only [kernel,mul_comm (T _ y)]

lemma response_raw (μ : Weights W) (ν : Weights V) (T : W → V → ℝ)
    (r : ℝ) (y : V) :
    response μ (raw ν T r) T y = (encode μ ν T)ᵀ * raw μ (Weighted.flip T) r y := by
  ext l k
  cases k
  rw [response_entry,Weights.mean,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  simp only [raw,Tensor.vec,Matrix.transpose_apply,Matrix.of_apply,Weighted.flip,encode]
  conv_lhs => rw [← Real.mul_self_sqrt (μ.nonneg i)]
  ring

lemma response_variance (h : Variance μ x a) (ho : Weighted.Op μ ν T b) (hb : 0 < b) :
    Variance ν (response μ x T) (b*a) := by
  intro v
  have he := ho.adj hb (fun i => ⟪v,x i⟫)
  simp only [Weighted.energy,Ent.action,Weighted.flip] at he
  simp only [response,real_inner_comm v (moment _ _ _),moment_test]
  rw [mul_assoc]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hb.le
  simpa only [real_inner_comm v] using h v


end Residual

end Subthree.Frob
