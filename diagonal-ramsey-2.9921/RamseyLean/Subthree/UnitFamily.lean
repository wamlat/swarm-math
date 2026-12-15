import Subthree.PartialSandwich

/-! Use the matrix units of the lifted operator as the new matrix family. -/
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

def units (A : J → Matrix I K ℝ) (p : K × K) : Matrix I I ℝ :=
  Matrix.of fun i j => liftFamily A (i,j) p

omit [Fintype I] [Fintype K] in
lemma units_table (A : J → Matrix I K ℝ) : table (units A) = liftFamily A := rfl

lemma units_order (A : J → Matrix I K ℝ) (B : J → Matrix I K ℝ) {M : Matrix J J ℝ}
    (hp : (M-(table A)ᵀ*table A).PosSemidef)
    (he : table A * M * (table A)ᵀ = table B * (table B)ᵀ) :
    (sumGram B - sumGram (units A)).PosSemidef := by
  have hh := hp.mul_mul_conjTranspose_same (table A)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,he] at hh
  rw [← table_partial,← table_partial,units_table,partial_lift,← partial_sub]
  exact partial_pos hh

lemma units_action (A : J → Matrix I K ℝ) (v : Vec K) (z : Vec I) :
    applyAll (units A) z * box (Equiv.refl _) v v = applyAll A v * (applyAll A v)ᵀ * z := by
  rw [← lift_dyad]
  ext i j
  cases j
  change _ = (Quad.flatten (liftFamily A * box (Equiv.refl _) v v) * z) i ()
  simp only [Matrix.mul_apply,applyAll,Matrix.of_apply,Quad.flatten,flat,units,
    Equiv.refl_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_right_comm _ _ _


end Residual

end Subthree.Frob
