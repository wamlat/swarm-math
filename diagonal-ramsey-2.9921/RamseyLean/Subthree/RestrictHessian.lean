import Subthree.NoOutlier

/-! Restrict a negative semidefinite form to the exceptional
coordinate and the mean of the remaining coordinates. -/
noncomputable section
namespace Subthree.Regular
open Real Finset

variable {m : ℕ}

def Negative (D : Fin m → Fin m → ℝ) : Prop :=
  ∀ v : Fin m → ℝ, (∑ i, v i * ∑ j, D i j * v j) ≤ 0

/-- D is the conditional covariance divided by the mean, minus 2I.
Multiplication by the coefficient vector removes the covariance. -/
structure Curvature (w : Fin m → ℝ) (d : ℝ) where
  D : Fin m → Fin m → ℝ
  neg : Negative D
  along : ∀ i, ∑ j, D i j * w j = -2 * w i
  mixed : ∀ i j, w i ≠ w j → D i j = -d

namespace Curvature
variable {d : ℝ} {w : Fin m → ℝ} (H : Curvature w d)

lemma pair (i j : Fin m) :
    H.D i i + H.D j j - H.D i j - H.D j i ≤ 0 := by
  have h := H.neg (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,ite_mul,
    mul_one,one_mul,mul_zero,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true] at h
  linarith only [h]

variable {i : Fin m} {x y n : ℝ}

lemma group {f : Fin m → ℝ} {a : ℝ} (hn : ((univ.erase i).card:ℝ) = n)
    (ha : ∀ j, j ≠ i → f j = a) :
    ∑ j, f j = f i + n*a := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, f j = ∑ _j ∈ univ.erase i, a :=
    sum_congr rfl (fun j hj => ha j (mem_erase.mp hj).1)
  rw [h,sum_const,nsmul_eq_mul,hn]

lemma off (hi : w i = x) (hw : ∀ j, j ≠ i → w j = y) (j : Fin m) :
    H.D j i*x + (∑ l ∈ univ.erase i, H.D j l)*y = -2*w j := by
  have h := H.along j
  rw [← add_sum_erase _ _ (mem_univ i),hi] at h
  rw [Finset.sum_mul]
  rw [← h]
  exact congrArg (_ + ·) (sum_congr rfl fun l hl => by rw [hw l (mem_erase.mp hl).1])

include H in
lemma restrict (hi : w i = x) (hw : ∀ j, j ≠ i → w j = y)
    (hn : ((univ.erase i).card:ℝ) = n) (hn' : 0 < n)
    (hx : 0 < x) (hxy : x < y) : Tilt.Nonpositive n x y d := by
  have hy := hx.trans hxy
  have hr := H.off hi hw i
  have he : (∑ j ∈ univ.erase i, H.D i j) = n*(-d) := by
    have e : (∑ j ∈ univ.erase i, H.D i j) = ∑ _j ∈ univ.erase i, -d :=
      sum_congr rfl (fun j hj => H.mixed i j (by rw [hi,hw j (mem_erase.mp hj).1]; exact hxy.ne))
    rw [e,sum_const,nsmul_eq_mul,hn]
  rw [hi,he] at hr
  have hdiag : H.D i i = n*d*y/x - 2 := by field_simp; linarith only [hr]
  intro v z
  let u (j : Fin m) := if j = i then v else z/n
  have hu : u i = v := by simp [u]
  have act (j : Fin m) : ∑ l, H.D j l * u l =
      H.D j i*v + (∑ l ∈ univ.erase i, H.D j l)*(z/n) := by
    rw [← add_sum_erase _ _ (mem_univ i),hu,Finset.sum_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun l hl => by
      simp [u,(mem_erase.mp hl).1])
  have h := H.neg u
  have hv (j : Fin m) (hj : j ≠ i) :
      u j * ∑ l, H.D j l * u l = z/n * (-d*v + (d*x/y - 2)*(z/n)) := by
    have hm := H.mixed j i (by rw [hi,hw j hj]; exact hxy.ne')
    have hh := H.off hi hw j
    rw [hm,hw j hj] at hh
    have ht : (∑ l ∈ univ.erase i, H.D j l) = d*x/y - 2 := by
      field_simp
      linarith only [hh]
    rw [act,hm,ht,show u j = z/n by simp [u,hj]]
  rw [group hn hv,hu,act,he,hdiag] at h
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

end Curvature
end Subthree.Regular
