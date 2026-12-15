import Subthree.BandMeans

/-! Use the directional variance bound to average a whole family of responses. -/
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

lemma mean_family (v : V → Vec I) (h : Variance ν v a) (A : J → Matrix K I ℝ) :
    ν.mean (fun y => ‖applyAll A (v y)‖^2) ≤ a * ‖table A‖^2 := by
  simp only [action_norm,Labels.mean_fin,table_norm,mul_sum]
  exact sum_le_sum (fun j _ => h.measure (A j))

lemma family_linear (A : J → Matrix I K ℝ) (x : Vec I) (z : Vec K) (v : Vec J) :
    ⟪x,applyAll A z * v⟫ = ∑ j, v j () * ⟪x,A j*z⟫ := by
  simp only [entries,Matrix.mul_apply,applyAll,Matrix.of_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [← mul_sum]
  ring


end Residual

end Subthree.Frob
