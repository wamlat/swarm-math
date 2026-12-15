import Subthree.NormalBracket

/-! The linear part of the mesh polynomial uses the sign of the quantile. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

open Set

lemma mpos : 0 < (M:ℝ) := by norm_num [M]
lemma total_value : (total:ℝ) = 72*(M:ℝ)^2*E := by
  simp only [total,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
lemma total_pos : 0 < (total:ℝ) := by
  rw [total_value]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos mpos)) base

lemma lo_value (i : ℕ) : Mesh.lo i = (i:ℝ)/M := by norm_num [M,Mesh.lo]
lemma hi_value (i : ℕ) : Mesh.hi i = ((i:ℝ)+1)/M := by norm_num [M,Mesh.hi]

lemma lo_hi (i : ℕ) : Mesh.lo i ≤ Mesh.hi i := by
  rw [lo_value,hi_value]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) mpos.le

lemma z_sign {p : Q} (hp : p.v ∈ Ioo (0:ℝ) 1) :
    0 ≤ Normal.z p.v ↔ p.d ≤ 2*p.n := by
  have hz : Normal.C 0 = 1/2 := by
    have h := Normal.reflect_cdf 0
    rw [neg_zero] at h
    linarith only [h]
  rw [← Normal.strict.le_iff_le,hz,Normal.inv hp,Q.v,
    div_le_div_iff₀ (by norm_num) p.dp,one_mul,mul_comm _ (2:ℝ)]
  exact_mod_cast Iff.rfl

lemma linear_eq (x y : ℝ) :
    (total:ℝ) * (x/M * (y/A)/3) = 24*M*A*x*y := by
  have := mpos
  have := apos
  rw [total_value,← A_sq]
  field_simp
  ring

lemma linear_bound {p : Q} {l u : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1)
    (hl : grid l ≤ |Normal.z p.v|) (hu : |Normal.z p.v| ≤ grid u) (i : ℕ) :
    (total:ℝ)*(max (Mesh.lo i*Normal.z p.v) (Mesh.hi i*Normal.z p.v)/3) ≤
      (linearPlus p u i:ℝ) - linearMinus p l i := by
  by_cases h : p.d ≤ 2*p.n
  · have hs := (z_sign hp).mpr h
    rw [max_eq_right (mul_le_mul_of_nonneg_right (lo_hi i) hs),
      linearPlus,linearMinus,ite_eq_left h,ite_eq_left h,Nat.cast_zero,sub_zero]
    have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (Mesh.edge i).le
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num :
      (0:ℝ) ≤ 3)) total_pos.le).trans_eq ?_
    rw [hi_value,grid,linear_eq]
    push_cast
    rfl
  have hs := (lt_of_not_ge (mt (z_sign hp).mp h)).le
  rw [abs_of_nonpos hs] at hl
  rw [max_eq_left (mul_le_mul_of_nonpos_right (lo_hi i) hs),
    linearPlus,linearMinus,ite_eq_right h,ite_eq_right h,Nat.cast_zero,zero_sub]
  have he := mul_le_mul_of_nonneg_left (le_neg.mp hl) (Mesh.start i)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num :
    (0:ℝ) ≤ 3)) total_pos.le).trans_eq ?_
  rw [lo_value,grid,mul_neg,neg_div,mul_neg,linear_eq]
  push_cast
  rfl

end Enclose
end Subthree.Regular
