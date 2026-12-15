import Subthree.ShiftMatrix

/-! Compress only one coordinate and the full group at one
other weight. All remaining weights may be arbitrary. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Finset
open scoped Topology

namespace Rotating
variable {m : ℕ} {w : Fin m → ℝ} {d y n : ℝ}
    {i : Fin m} {s : Finset (Fin m)} (h : Rotating w d)

def test (i : Fin m) (s : Finset (Fin m)) (u v : ℝ) (j : Fin m) :=
  (if i = j then u else 0) + (if j ∈ s then v else 0)

lemma dot (i : Fin m) (s : Finset (Fin m)) (u v : ℝ) (f : Fin m → ℝ) :
    ∑ j, test i s u v j * f j = u*f i + v*(∑ j ∈ s, f j) := by
  simp only [test,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    mem_univ,↓reduceIte,← Finset.sum_filter,filter_mem_eq_inter,univ_inter,Finset.mul_sum]

lemma total (i : Fin m) (s : Finset (Fin m)) (u v : ℝ) :
    ∑ j, test i s u v j = u+v*s.card := by
  simpa [nsmul_eq_mul] using dot i s u v (fun _ => 1)

lemma inside (hs : ∀ l, l ∈ s ↔ w l = y) (hy : 0 < y) {j : Fin m} (hj : j ∈ s) :
    ∑ l ∈ s, h.M j l = L w d/y-2 := by
  have hw := (hs j).mp hj
  have he : (∑ l ∈ s, h.M j l)*y = L w d - 2*y := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ l ∈ s, h.M j l*w l :=
        sum_congr rfl (fun l hl => by rw [(hs l).mp hl])
      _ = ∑ l, h.M j l*w l := sum_subset (subset_univ _) (by
        intro l _ hl
        rw [h.separate (fun h' => hl ((hs l).mpr (h'.symm.trans hw))),zero_mul])
      _ = _ := by rw [row,hw]
  field_simp
  linarith only [he]

lemma test_form (hs : ∀ l, l ∈ s ↔ w l = y) (hy : 0 < y) (hxy : w i < y)
    (u v : ℝ) :
    (∑ j, test i s u v j * ∑ l, h.M j l * test i s u v l) =
      (h.B i-2)*u^2 + (s.card:ℝ)*(L w d/y-2)*v^2 := by
  let f := fun j => ∑ l, h.M j l * test i s u v l
  have act (j : Fin m) : f j = u*h.M j i + v*(∑ l ∈ s, h.M j l) := by
    unfold f
    rw [← dot i s u v (fun l => h.M j l)]
    exact sum_congr rfl (fun l _ => mul_comm _ _)
  have hi : f i = u*(h.B i-2) := by
    have he : ∑ l ∈ s, h.M i l = 0 := sum_eq_zero fun l hl =>
      h.separate (fun hh => hxy.ne (hh.trans ((hs l).mp hl)))
    rw [act,he,B]
    ring
  have hj : ∑ j ∈ s, f j = ∑ _j ∈ s, v*(L w d/y-2) := by
    apply sum_congr rfl
    intro j ht
    rw [act,h.inside hs hy ht,h.separate (show w j ≠ w i from
      fun he => hxy.ne (he.symm.trans ((hs j).mp ht))),mul_zero,zero_add]
  rw [dot i s u v f,hi,hj,sum_const,nsmul_eq_mul]
  ring

lemma submatrix (hs : ∀ l, l ∈ s ↔ w l = y) (hy : 0 < y) (hxy : w i < y)
    (hn : (s.card:ℝ) = n) (hp : 0 < n) :
    Tilt.Block n (w i) y d (L w d) (h.B i) := by
  refine ⟨h.lower i,fun hb => h.alone hb,?_,?_⟩
  · intro hl
    have hsum : 0 < ∑ l, w l :=
      Finset.sum_pos (fun j _ => h.positive j) ⟨i,mem_univ i⟩
    have hd : 0 < d := (mul_pos_iff_of_pos_right hsum).mp hl
    have hi : i ∉ s := fun hh => hxy.ne ((hs i).mp hh)
    have ht : ∑ j ∈ s, w j = n*y := by
      rw [sum_congr rfl (fun j hj => (hs j).mp hj),sum_const,nsmul_eq_mul,hn]
    have he : w i + n*y ≤ ∑ j, w j := by
      rw [← ht,← sum_insert hi]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (h.positive j).le)
    exact mul_le_mul_of_nonneg_left he hd.le
  · intro u v
    have hh := h.restricted (test i s u (v/n))
    rw [h.test_form hs hy hxy,total,hn,div_mul_cancel₀ _ hp.ne'] at hh
    have he : (L w d / (n*y) - d - 2/n)*v^2 =
        n*(L w d/y-2)*(v/n)^2-d*v^2 := by field_simp; ring
    rw [he]
    linarith only [hh]

end Rotating
end Subthree.Regular
