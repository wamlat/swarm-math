import Subthree.PieceRectangles

/-! Positivity controls the norm of the action by the quadratic
form, both at finite indices and on the limiting space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma positive_energy {M : Matrix I I ℝ} (hp : M.PosSemidef) (X : Matrix I J ℝ) :
    0 ≤ ⟪X,M*X⟫ := by
  obtain ⟨s⟩ := positive_root hp
  rw [← s.gram,Matrix.mul_assoc,← move_left,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma energy_bound {M : Matrix I I ℝ} {c : ℝ} (hp : M.PosSemidef) (hc : 0 ≤ c)
    (h : Op M c) (X : Matrix I J ℝ) : ‖M*X‖^2 ≤ c * ⟪X,M*X⟫ := by
  obtain ⟨s⟩ := positive_root hp
  calc
    _ = ‖s.S*(s.S*X)‖^2 := by rw [← Matrix.mul_assoc,s.square]
    _ ≤ (√c*‖s.S*X‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (s.op hc h _) _
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt hc,← real_inner_self_eq_norm_sq,move_left,
        ← Matrix.mul_assoc,s.gram]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace RowOp
variable {D : RowOp I n} (hp : D.Positive)
include hp

lemma energy (x : Space (Mats I J)) : ‖D.act J x‖^2 ≤ D.C * ⟪x,D.act J x⟫ := by
  obtain ⟨u,rfl⟩ := representative x
  rw [act,Maps.lift_image]
  apply le_of_tendsto_of_tendsto ((image_norm _).pow 2) ((image_inner _ _).const_mul D.C)
  filter_upwards [D.bound] with i hi
  exact energy_bound (hp i) D.nn hi _

lemma annihilate {x : Space (Mats I J)} (h : ⟪x,D.act J x⟫ ≤ 0) : D.act J x = 0 := by
  have he := (energy hp x).trans (mul_nonpos_of_nonneg_of_nonpos D.nn h)
  exact norm_eq_zero.mp (by nlinarith only [he])

end RowOp
end Subthree.Frob
