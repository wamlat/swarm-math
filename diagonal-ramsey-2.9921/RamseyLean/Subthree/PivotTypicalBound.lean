import Subthree.PivotUpperSum

/-! An upper bound tested along typical selections controls the mean of a bounded observable. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

variable {P Q : (∀ i, W i) → Prop}
lemma Typical.bound (h : Typical μ P) (hq : ∀ i w, 0 ≤ q i w)
    (hb : Bounded fun i => (μ i).mean (q i))
    (hm : ∀ᶠ i in U, ∀ w, f i w ≤ M)
    (hl : ∀ w, P w → Bounded (fun i => q i (w i)) → AtMost (fun i => f i (w i)) b) :
    AtMost (fun i => (μ i).mean (f i)) b := by
  apply AtMost.of_eventually
  intro a ha
  obtain ⟨c,hc,hca⟩ := exists_between ha
  let A : Event W := fun i => {w | c ≤ f i w}
  have hp : prob μ A = 0 := by
    by_contra hn
    obtain ⟨w,hw,hd,hs⟩ := h.select (lt_of_le_of_ne (prob_nn _ _) (Ne.symm hn)) hq hb
    obtain ⟨i,hi,ht⟩ := (hw.and ((hl w hs hd).eventually hc)).exists
    exact ht.not_ge hi
  have ht := ((prob_lim μ A).const_mul (M-c)).const_add c
  rw [hp,mul_zero,add_zero] at ht
  filter_upwards [hm,ht.eventually (ge_mem_nhds hca)] with i hi he
  refine le_trans ?_ he
  rw [← Weights.mean_scale,← (μ i).mean_const c,← Weights.mean_add]
  refine (μ i).mean_mono fun w => ?_
  unfold mark
  split
  · rw [mul_one,Weights.mean_const,add_sub_cancel]
    exact hi w
  · next hw =>
    rw [mul_zero,add_zero]
    exact le_of_not_ge hw

lemma Typical.support (μ : ∀ i, Weights (W i)) :
    Typical μ (fun w => ∀ᶠ i in U, 0 < (μ i).mass (w i)) := by
  let r := fun i (w : W i) => if 0 < (μ i).mass w then (0:ℝ) else 1
  have he (i : ℕ) : (μ i).mean (r i) = 0 := by
    apply sum_eq_zero
    intro w _
    rcases ((μ i).nonneg w).eq_or_lt with hw|hw
    · rw [← hw,zero_mul]
    · simp [r,hw]
  refine ⟨r,fun i w => by unfold r; split <;> norm_num,?_,?_⟩
  · simp only [he]
    exact tendsto_const_nhds
  intro w hw
  filter_upwards [hw.eventually (gt_mem_nhds zero_lt_one)] with i hi
  by_contra hn
  simp [r,hn] at hi

end Cells

end Subthree.Frob
