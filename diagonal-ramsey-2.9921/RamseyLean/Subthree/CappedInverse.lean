import Subthree.TwoAxes

/-! A bounded reciprocal with a positive lower cutoff in the
denominator. The estimates do not require a positive spectrum. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

def capInv (δ x : ℝ) := 1 / max x δ

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

lemma cap_pos (x : ℝ) : 0 < capInv δ x :=
  one_div_pos.mpr (hδ.trans_le (le_max_right _ _))

lemma cap_bound (x : ℝ) : |capInv δ x| ≤ 1/δ := by
  rw [abs_of_pos (cap_pos hδ x)]
  exact one_div_le_one_div_of_le hδ (le_max_right _ _)

lemma cap_continuous : Continuous (capInv δ) :=
  continuous_const.div (continuous_id.max continuous_const)
    (fun _ => (hδ.trans_le (le_max_right _ _)).ne')

lemma cap_difference {x y : ℝ} (h : x ≤ y) :
    0 ≤ capInv δ x - capInv δ y ∧ capInv δ x - capInv δ y ≤ (1/δ)^2 * (y-x) := by
  have hx := hδ.trans_le (le_max_right x δ)
  have hy := hδ.trans_le (le_max_right y δ)
  have ht := max_le_max h (le_rfl : δ ≤ δ)
  have hu := (max_sub_max_le_max y δ x δ).trans (max_le le_rfl (by linarith))
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hx ht),?_⟩
  calc
    _ = (1 / max x δ * (1 / max y δ)) * (max y δ - max x δ) := by
      unfold capInv
      field_simp
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul (mul_le_mul (one_div_le_one_div_of_le hδ (le_max_right _ _))
        (one_div_le_one_div_of_le hδ (le_max_right _ _)) (by positivity) (by positivity))
        hu (sub_nonneg.mpr ht) (by positivity)

lemma cap_compare (x y : ℝ) :
    (capInv δ x - capInv δ y)^2 ≤
      (1/δ)^2 * ((x-y) * (capInv δ y - capInv δ x)) := by
  rcases le_total x y with h|h
  · obtain ⟨hl,hu⟩ := cap_difference hδ h
    apply le_trans (b := (1/δ)^2 * (y-x) * (capInv δ x-capInv δ y))
    · rw [sq (capInv δ x-capInv δ y)]
      exact mul_le_mul_of_nonneg_right hu hl
    exact le_of_eq (by ring)
  obtain ⟨hl,hu⟩ := cap_difference hδ h
  rw [← neg_sub (capInv δ y),neg_sq,sq (capInv δ y-capInv δ x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu hl

end Subthree.Frob
