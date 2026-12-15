import Subthree.VarianceArray

/-! A repeated support point or a zero weight leaves a coordinate
free for perturbation to an arbitrary new scale. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {r : Range} {n : ℕ} {p : ArrayV n} {c : ℝ}

def Slot (r : Range) (p : ArrayV n) (c : ℝ) :=
  ∃ q ∈ allowed r n, act q = act p ∧ ∃ i, q.2 i = c

lemma slot_at (h : p ∈ allowed r n) (i : Fin n) : Slot r p (p.2 i) :=
  ⟨p,h,rfl,i,rfl⟩

lemma slot_empty (h : p ∈ allowed r n) {i : Fin n} (hi : p.1 i = 0)
    (hc : c ∈ Icc 0 r.C) : Slot r p c := by
  let q : ArrayV n := (p.1,fun k => if k = i then c else p.2 k)
  refine ⟨q,⟨h.1,?_,h.2.2⟩,?_,i,by simp [q]⟩
  · intro k
    by_cases hk : k = i <;> simp [q,hk,hc,h.2.1 k]
  ext f
  unfold act
  apply sum_congr rfl
  intro k _
  by_cases hk : k = i <;> simp [q,hk,hi]

def merge (p : ArrayV n) (i j : Fin n) : ArrayV n :=
  (fun k => p.1 k + (if k = j then p.1 i else 0) - (if k = i then p.1 i else 0),p.2)

lemma merge_action {i j : Fin n} (e : p.2 i = p.2 j) : act (merge p i j) = act p := by
  ext f
  simp only [act,merge,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,
    sum_ite_eq',Finset.mem_univ,ite_true,e,add_sub_cancel_right]

lemma merge_mass (p : ArrayV n) (i j : Fin n) : mass (merge p i j) = mass p := by
  simp [mass,merge,sum_add_distrib,sum_sub_distrib]

lemma slot_double (h : p ∈ allowed r n) {i j : Fin n} (hij : i ≠ j)
    (he : p.2 i = p.2 j) (hc : c ∈ Icc 0 r.C) : Slot r p c := by
  have hi : (merge p i j).1 i = 0 := by simp [merge,hij]
  have hn : merge p i j ∈ allowed r n := by
    refine ⟨?_,h.2.1,by rw [merge_mass]; exact h.2.2⟩
    intro k
    by_cases hk : k = i
    · rw [hk,hi]
    simp only [merge,ite_eq_right hk,sub_zero]
    exact add_nonneg (h.1 k) (ite_nonneg (h.1 i) le_rfl)
  obtain ⟨q,hq,hm,hk⟩ := slot_empty hn hi hc
  exact ⟨q,hq,hm.trans (merge_action he),hk⟩

end Subthree.Marginal.Extreme
