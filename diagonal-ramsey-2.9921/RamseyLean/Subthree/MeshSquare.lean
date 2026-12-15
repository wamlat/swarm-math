import Subthree.MeshLinear

/-! Compare the quadratic terms at both ends of each interval. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose


lemma q_sign (u : ℕ) : (grid u)^2/24-1/9 ≤ 0 ↔ 3*u^2 ≤ 8*E := by
  rw [grid_sq,val,Nat.cast_pow,sub_nonpos,div_div,div_le_div_iff₀
    (mul_pos base (by norm_num)) (by norm_num)]
  have he : 3*u^2 ≤ 8*E ↔ (3:ℝ)*(u:ℝ)^2 ≤ 8*E := by norm_cast
  rw [he]
  constructor <;> intro h <;> linarith only [h]

lemma q_peak (u i : ℕ) :
    max ((Mesh.lo i)^2*((grid u)^2/24-1/9)) ((Mesh.hi i)^2*((grid u)^2/24-1/9)) =
      ((edge u i:ℝ)/M)^2*((grid u)^2/24-1/9) := by
  have h := pow_le_pow_left₀ (Mesh.start i) (lo_hi i) 2
  by_cases hu : 3*u^2 ≤ 8*E
  · rw [max_eq_left (mul_le_mul_of_nonpos_right h ((q_sign u).mpr hu)),edge,
      ite_eq_left hu,lo_value]
  rw [max_eq_right (mul_le_mul_of_nonneg_right h (lt_of_not_ge (mt (q_sign u).mp hu)).le),
    edge,ite_eq_right hu,hi_value,Nat.cast_add,Nat.cast_one]

lemma q_eq (u j : ℕ) :
    (total:ℝ)*(((j:ℝ)/M)^2*((grid u)^2/24-1/9)) =
      (j:ℝ)^2*(3*(u:ℝ)^2) - (j:ℝ)^2*(8*E) := by
  have := mpos
  have := base
  rw [total_value,grid_sq,val,Nat.cast_pow]
  field_simp
  ring

lemma q_bound {z : ℝ} {u : ℕ} (hu : |z| ≤ grid u) (i : ℕ) :
    (total:ℝ)*max ((Mesh.lo i)^2*(z^2/24-1/9)) ((Mesh.hi i)^2*(z^2/24-1/9)) ≤
      (edge u i:ℝ)^2*(3*(u:ℝ)^2) - (edge u i:ℝ)^2*(8*E) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  have he := sub_le_sub_right (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 24)) (1/9)
  rw [← q_eq,← q_peak]
  exact mul_le_mul_of_nonneg_left (max_le_max (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))) total_pos.le

end Enclose
end Subthree.Regular
