import Subthree.DualMoment
import Subthree.Radius
import Subthree.Stationarity

/-! Compress the positive coordinates at a dual maximum. Once its
stationarity conditions are established, their equality follows
from the sign and covariance arguments. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace Box
variable {n : ℕ} {d t : ℝ} {y : Fin n → ℝ} {g : Family}

def take (s : Finset (Fin n)) (y : Fin n → ℝ) (i : Fin s.card) :=
  y (s.equivFin.symm i).val

def Necessary : Prop :=
  ∀ d ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ (n : ℕ) (y a : Fin n → ℝ),
  Best d t y a → ∀ s : Finset (Fin n), 0 < s.card → (∀ i, i ∈ s ↔ 0 < a i) →
    Nonempty (Critical (take s (fun i => a i / (1+t*a i))))

lemma common (hc : Necessary) (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hy : Maximum d t y) {s : Finset (Fin n)} (hs : 0 < s.card)
    (he : ∀ i, i ∈ s ↔ 0 < y i) :
    ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have ha (i : Fin n) : i ∈ s ↔ 0 < coeff t y i := by
    rw [he,coeff,arg,div_pos_iff_of_pos_right (sub_pos.mpr (below hd.1 ht hy.1 i))]
  have hu : (fun i => coeff t y i / (1+t*coeff t y i)) = y :=
    funext fun i => tilt (below hd.1 ht hy.1 i)
  have h := hc d hd t ht n y _ (best hd.1 ht hy) s hs ha
  rw [hu] at h
  obtain ⟨c⟩ := h
  intro i hi j hj
  simpa only [take,Equiv.symm_apply_apply] using
    c.equal (s.equivFin ⟨i,hi⟩) (s.equivFin ⟨j,hj⟩)

lemma sum_closed (hr : Radial g) (hd : d ∈ Ioo (0:ℝ) 1) (hy : y ∈ feasible n d)
    (s : Finset (Fin n)) (hs : 0 < s.card) :
    ∑ i ∈ s, y i ≤ s.card * (g s.card hs).theta d := by
  let K := (s.card:ℝ) * (g s.card hs).theta d
  have hh : feasible n d ⊆ {z | ∑ i ∈ s, z i ≤ K} :=
    closure_minimal (fun _ h => sum_bound hr hd h s hs)
      (isClosed_le (continuous_finsetSum s fun i _ => continuous_apply i) continuous_const)
  exact hh hy

theorem peak_of_common (hr : Radial g)
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hy : Maximum d t y)
    (hc : ∀ s : Finset (Fin n), 0 < s.card → (∀ i, i ∈ s ↔ 0 < y i) →
      ∀ i ∈ s, ∀ j ∈ s, y i = y j) :
    ∃ m : ℕ, ∃ hm : 0 < m, value t y ≤ m/2*f (t*(g m hm).theta d) := by
  let s := Finset.univ.filter (fun i => 0 < y i)
  have he (i : Fin n) : i ∈ s ↔ 0 < y i := by simp [s]
  have hh : value t y = (∑ i ∈ s, f (t*y i))/2 := by
    unfold value
    rw [Finset.sum_subset (Finset.subset_univ s) (by
      intro i _ h
      have h0 : y i = 0 := le_antisymm (le_of_not_gt (mt (he i).mpr h)) ((box n hd.1 hy.1).1 i)
      simp [h0,f])]
  rw [hh]
  by_cases hs : 0 < s.card
  · refine ⟨s.card,hs,?_⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    have hz := hc s hs he
    have hv : (∑ j ∈ s, y j) = s.card * y i :=
      (Finset.sum_congr rfl fun j hj => hz j hj i hi).trans (by rw [sum_const,nsmul_eq_mul])
    have hpos : (0:ℝ) < s.card := by exact_mod_cast hs
    have hu := (mul_le_mul_iff_right₀ hpos).mp (hv.ge.trans (sum_closed hr hd hy.1 s hs))
    have ef : (∑ j ∈ s, f (t*y j)) = s.card * f (t*y i) := by
      calc
        _ = ∑ _j ∈ s, f (t*y i) := sum_congr rfl fun j hj => by rw [hz j hj i hi]
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    rw [ef,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (f_mono (mul_nonneg ht.1.le ((he i).mp hi).le)
      (mul_le_mul_of_nonneg_left hu ht.1.le)
      ((mul_le_of_le_one_right ht.1.le ((g _ hs).unit hd)).trans_lt ht.2)) (by positivity)
  · refine ⟨1,by decide,?_⟩
    have h0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0,sum_empty,zero_div]
    apply mul_nonneg (by positivity)
    exact f_nn ((mul_le_of_le_one_right ht.1.le ((g 1 (by decide)).unit hd)).trans_lt ht.2)

theorem peak (hr : Radial g) (hc : Necessary)
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hy : Maximum d t y) :
    ∃ m : ℕ, ∃ hm : 0 < m, value t y ≤ m/2*f (t*(g m hm).theta d) :=
  peak_of_common hr hd ht hy (fun _ => common hc hd ht hy)

end Box
end Subthree.Regular
