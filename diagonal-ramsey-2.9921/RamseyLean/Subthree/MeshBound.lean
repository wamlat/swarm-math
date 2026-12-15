import Subthree.MeshSquare
import Subthree.NormalHeight

/-! Assemble the two endpoint bounds, including upward rounding of the radius. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

open Set

lemma sub_upper (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)

lemma poly_bound {p : Q} {l u : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1)
    (hl : grid l ≤ |Normal.z p.v|) (hu : |Normal.z p.v| ≤ grid u) (i : ℕ) :
    Mesh.poly i (Normal.z p.v) ≤ (major p l u i:ℝ)/total := by
  rw [le_div_iff₀ total_pos,mul_comm]
  unfold major Mesh.poly
  dsimp only
  apply le_trans _ (sub_upper _ _)
  push_cast
  rw [mul_add,mul_add,mul_one]
  linarith only [linear_bound hp hl hu i,q_bound hu i]

lemma bound_nn {p : ℝ} {i : ℕ} (hp : p ∈ Ioo (0:ℝ) 1) (hi : i < 128) :
    0 ≤ Mesh.hi i * Mesh.bound normalBell p i := by
  have hh : (i:ℝ) ≤ 128 := by exact_mod_cast hi.le
  have h : (Mesh.lo i)^2 ≤ 1/3 := by
    apply le_trans (pow_le_pow_left₀ (Mesh.start i)
      (by unfold Mesh.lo; linarith only [hh] : Mesh.lo i ≤ 1/8) 2) (by norm_num)
  exact mul_nonneg (Mesh.edge i).le (mul_nonneg (div_pos (normalBell.pos _ hp) hp.1).le
    ((Barrier.positive h).le.trans (Mesh.dominate le_rfl (lo_hi i) _)))

lemma radius_bound {p : Q} {l u y : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1)
    (hl : grid l ≤ |Normal.z p.v|) (hu : |Normal.z p.v| ≤ grid u)
    (hy : height l y = true) (i : ℕ) :
    Mesh.hi i * Mesh.bound normalBell p.v i ≤ val (radius p l u y i) := by
  have hh := height_value hp hl hy
  have ha := div_le_div_of_nonneg_right hh hp.1.le
  have hb := (mul_le_mul_of_nonneg_left (poly_bound hp hl hu i)
    (div_pos (normalBell.pos _ hp) hp.1).le).trans
      (mul_le_mul_of_nonneg_right ha (div_nonneg (Nat.cast_nonneg _) total_pos.le))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Mesh.edge i).le)
  unfold radius
  apply le_trans _ (upper_div _ _)
  rw [hi_value,val,Q.v,div_div_eq_mul_div]
  push_cast
  exact le_of_eq (by ring)

end Enclose
end Subthree.Regular
