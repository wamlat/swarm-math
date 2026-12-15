import Subthree.CrossMap

/-! The action energy is a bilinear evaluation on two second powers. -/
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

omit [Fintype J] in
lemma crossMap_gram (A : J → Matrix I K ℝ) (v : Vec K) :
    Quad.flatten (crossMap A * box (Equiv.refl _) v v) = (applyAll A v)ᵀ*applyAll A v := by
  ext j l
  change (crossMap A * box (Equiv.refl _) v v) (j,l) () = _
  rw [crossMap_entry,entries,Matrix.mul_apply]
  rfl

lemma crossMap_eval (A : J → Matrix I K ℝ) (v : Vec K) (z : Vec J) :
    ‖applyAll A v * z‖^2 =
      ⟪box (Equiv.refl _) z z,crossMap A * box (Equiv.refl _) v v⟫ := by
  rw [← flat_inner (Equiv.refl _),box_flat]
  change _ = ⟪_,Quad.flatten _⟫
  rw [crossMap_gram,move_right,Matrix.transpose_transpose,Matrix.mul_assoc,← move_left,
    real_inner_self_eq_norm_sq]

lemma analysis_inner (μ : Weights W) (ν : Weights V) (x : W → Vec I) (v : V → Vec J)
    (M : Matrix I J ℝ) :
    encode μ ν (fun w y => ⟪x w,M*v y⟫) = analysis μ x * M * (analysis ν v)ᵀ := by
  ext w y
  rw [Matrix.mul_assoc,Matrix.mul_apply,encode,Matrix.of_apply,entries,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,analysis,rows,Matrix.of_apply,
    mul_left_comm (M _ _) (√(ν.mass _)),← mul_sum]
  ring


end Residual

end Subthree.Frob
