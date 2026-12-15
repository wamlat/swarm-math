import Subthree.DyadicMass

/-! Delete heavy rows and columns simultaneously. The support retained
is a submatrix of the thresholded joint frequencies. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {M : I → J → ℝ} {δ a b : ℝ}

def turn (M : I → J → ℝ) (q : J) (l : I) := M l q

def trim (M : I → J → ℝ) (δ a b : ℝ) (l : I) (q : J) :=
  if l ∈ heavy M δ a ∨ q ∈ heavy (turn M) δ b then 0 else level δ (M l q)

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
lemma turn_joint (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ) :
    turn (joint μ n f h) = joint μ n h f := funext fun q => funext fun l =>
  joint_swap μ n f h l q

lemma trim_swap (M : I → J → ℝ) (δ a b : ℝ) (l : I) (q : J) :
    trim M δ a b l q = trim (turn M) δ b a q l := by
  simp only [trim,show turn (turn M) = M from rfl,show turn M q l = M l q from rfl,or_comm]

lemma trim_nonneg (hd : 0 < δ) (M : I → J → ℝ) (a b : ℝ) (l : I) (q : J) :
    0 ≤ trim M δ a b l q ∧ trim M δ a b l q ≤ level δ (M l q) := by
  have he : 0 ≤ level δ (M l q) := by
    unfold level
    split
    · exact hd.le.trans ‹_›
    exact le_rfl
  unfold trim
  split
  · exact ⟨le_rfl,he⟩
  exact ⟨he,le_rfl⟩

lemma trim_row (hd : 0 < δ) (ha : 0 ≤ a * ell δ) (M : I → J → ℝ) (b : ℝ) (l : I) :
    ∑ q, trim M δ a b l q ≤ a*ell δ := by
  by_cases hl : l ∈ heavy M δ a
  · simpa only [trim,hl,true_or,ite_true,sum_const_zero] using ha
  apply le_trans _ (not_lt.mp (show ¬ a*ell δ < mass M δ l from
    fun h => hl (mem_filter.mpr ⟨mem_univ _,h⟩)))
  exact sum_le_sum fun q _ => (trim_nonneg hd M a b l q).2

def deleted (M : I → J → ℝ) (δ a : ℝ) (l : I) (q : J) :=
  if l ∈ heavy M δ a then level δ (M l q) else 0

omit [DecidableEq J] in
lemma deleted_sum (M : I → J → ℝ) (δ a : ℝ) :
    ∑ l, ∑ q, deleted M δ a l q = ∑ l ∈ heavy M δ a, mass M δ l := by
  have he (l : I) : (∑ q, deleted M δ a l q) =
      if l ∈ heavy M δ a then mass M δ l else 0 := by
    by_cases hl : l ∈ heavy M δ a <;> simp [deleted,hl,mass]
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma trim_error (hd : 0 < δ) (hc : 0 < C) (hu : ∀ l q, M l q ≤ C)
    (a b : ℝ) (l : I) (q : J) :
    (level δ (M l q) - trim M δ a b l q)^2 ≤
      C * (deleted M δ a l q + deleted (turn M) δ b q l) := by
  have he : 0 ≤ level δ (M l q) ∧ level δ (M l q) ≤ C := by
    unfold level
    split
    · exact ⟨hd.le.trans ‹_›,hu _ _⟩
    exact ⟨le_rfl,hc.le⟩
  have h₁ := mul_le_mul_of_nonneg_right he.2 he.1
  have h₂ := mul_nonneg hc.le he.1
  have he' : level δ (turn M q l) = level δ (M l q) := rfl
  by_cases hl : l ∈ heavy M δ a <;> by_cases hq : q ∈ heavy (turn M) δ b <;>
    simp [trim,deleted,hl,hq,he',pow_two] <;> linarith only [h₁,h₂]


lemma sum_error (hd : 0 < δ) (hc : 0 < C) (hu : ∀ l q, M l q ≤ C)
    (hr : ∑ l ∈ heavy M δ a, mass M δ l ≤ n*δ/2)
    (hs : ∑ q ∈ heavy (turn M) δ b, mass (turn M) δ q ≤ n*δ/2) :
    ∑ l, ∑ q, (level δ (M l q) - trim M δ a b l q)^2 ≤ C*(n*δ) := by
  have he := sum_le_sum (s := univ) fun l _ => sum_le_sum (s := univ)
    fun q _ => trim_error hd hc hu a b l q
  apply he.trans
  simp only [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [deleted_sum, sum_comm (f := fun l q => deleted (turn M) δ b q l),deleted_sum]
  linarith only [hr,hs]

structure Trimmed (M R : I → J → ℝ) (δ U V E : ℝ) : Prop where
  sub : ∀ l q, 0 ≤ R l q ∧ R l q ≤ level δ (M l q)
  rows : ∀ l, ∑ q, R l q ≤ U
  cols : ∀ q, ∑ l, R l q ≤ V
  loss : ∑ l, ∑ q, (level δ (M l q) - R l q)^2 ≤ E

theorem Family.trim_both (hf : Family μ f n k C) (hh : Family μ h n m D)
    (hd : 0 < δ) (hu : δ ≤ 1) (hr : shortCost n C D < n*δ)
    (hs : shortCost n D C < n*δ) :
    let M := joint μ n f h
    Trimmed M (trim M δ (height C D) (height D C)) δ
      (height C D * ell δ) (height D C * ell δ) (C*(n*δ)) := by
  intro M
  have he := zero_lt_one.trans_le (one_ell hd hu)
  have ha := (rates hf.constant hh.constant).2.2.2.2
  have hb := (rates hh.constant hf.constant).2.2.2.2
  refine ⟨trim_nonneg hd _ _ _,trim_row hd (mul_pos ha he).le _ _,?_,?_⟩
  · intro q
    simp_rw [fun l => trim_swap M δ (height C D) (height D C) l q]
    exact trim_row hd (mul_pos hb he).le _ _ _
  refine sum_error hd hf.constant (fun l q => (hf.joint_bound hh l q).2)
    (hf.trimming hh hd hu hr) ?_
  rw [turn_joint]
  exact hh.trimming hf hd hu hs

end Labels
end Subthree
