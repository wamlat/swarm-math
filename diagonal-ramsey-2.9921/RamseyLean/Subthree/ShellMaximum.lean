import Subthree.ActiveOptimum

/-! Transfer a maximum to a concrete ellipsoid. Only positive
coefficients survive in this formulation. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame
namespace Box
variable {m n : ℕ} {d t : ℝ}


open Ellipsoid

lemma optimal_active {y a : Fin n → ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : Best d t y a) (s : Finset (Fin n)) (hs : 0 < s.card)
    (he : ∀ i, i ∈ s ↔ 0 < a i) :
    ∃ C : Ellipsoid s.card, ∃ S : Shell C, S.Optimal d ∧
      S.w = take s (fun i => a i/(1+t*a i)) := by
  have hp (i : Fin s.card) : 0 < take s a i :=
    (he _).mp (s.equivFin.symm i).property
  let C : Ellipsoid s.card := ⟨hs,take s a,hp⟩
  obtain ⟨u,hu,hm⟩ := C.quantile hd
  let S : Shell C := ⟨u,hu,t,ht.1⟩
  refine ⟨C,S,⟨hd.1,hm,?_⟩,rfl⟩
  intro r hr hp' b hbp
  have ha (i) (hi : i ∉ s) : a i = 0 :=
    le_antisymm (le_of_not_gt (mt (he i).mpr hi)) (hb.2.1 i)
  have h := hb.2.2 _ (Active.feasible_pad s r hd.1 hr hp') _ (pad_pos s hbp)
  rw [dual_active,dual_take s t y a ha] at h
  exact h.trans (Active.dual_le (Active.closed s C u hd.1 hm hb.1))

def AtMax : Prop := ∀ {j : ℕ} {C : Ellipsoid j} (S : Shell C) {p : ℝ},
  S.Optimal p → AtLevel S.w

theorem level_of_optimal (h : AtMax) : LevelInput := by
  intro p hp u hu k y a hb s hs he
  obtain ⟨_,S,ho,hw⟩ := optimal_active hp hu hb s hs he
  rw [← hw]
  exact h S ho

lemma offer_unique {x a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hb : ∀ b : ℝ, 0 ≤ b → offer t x b ≤ offer t x a) :
    x = a/(1+t*a) := by
  have hp : 0 < 1+t*a := by positivity
  have hm : IsLocalMax (offer t x) a := by
    filter_upwards [lt_mem_nhds ha] with b h
    exact hb b h.le
  have hl := (hasDerivAt_id' a).const_mul t
  have hd : HasDerivAt (offer t x) (t^2*x-t+t/(1+t*a)) a := by
    convert ((((hasDerivAt_id' a).const_mul (t^2)).mul_const x).sub hl).add
      ((hl.const_add 1).log hp.ne') using 1
    · rfl
    ring
  have he := hm.hasDerivAt_eq_zero hd
  field_simp at he
  apply (eq_div_iff hp.ne').mpr
  apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
  linarith only [he]

theorem dual_unique {x a : Fin m → ℝ} (ht : 0 < t) (ha : ∀ i, 0 < a i)
    (hb : ∀ b : Fin m → ℝ, (∀ i, 0 ≤ b i) → dual t x b ≤ dual t x a) (i : Fin m) :
    x i = a i/(1+t*a i) := by
  apply offer_unique ht (ha i)
  intro z hz
  let b := fun j => if j = i then z else a j
  have hh (j) : 0 ≤ b j := by unfold b; split; exact hz; exact (ha j).le
  have h := hb b hh
  unfold dual at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => offer t (x j) (a j)) (Finset.mem_univ i)] at h
  have he : ∑ j ∈ Finset.univ.erase i, offer t (x j) (b j) =
      ∑ j ∈ Finset.univ.erase i, offer t (x j) (a j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [b,(Finset.mem_erase.mp hj).1,↓reduceIte]
  rw [he,show b i = z by simp [b]] at h
  linarith only [h]

end Box
end Subthree.Regular
