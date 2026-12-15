import Subthree.ClusterStable

/-! On indicator lists the weighted selection sum counts exactly the admitted assignments of matched positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def picks (G : L → L → Prop) (T : Fin d → Finset L) :=
  univ.filter fun a : Fin d → L => (∀ j, a j ∈ T j) ∧ fits G a

lemma picks_mem (G : L → L → Prop) (T : Fin d → Finset L) (a : Fin d → L) :
    a ∈ picks G T ↔ (∀ j, a j ∈ T j) ∧ fits G a := by simp [picks]

omit [Fintype W] in
lemma Bits.word_entry (hu : Bits u) (hv : Bits v) (w : W × W) (a : Fin d → L) :
    monomial u a w.1 * monomial v a w.2 =
      if ∀ j, a j ∈ matchSet u v w then 1 else 0 := by
  rw [monomial,monomial,← prod_mul_distrib]
  split
  · rename_i h
    exact prod_eq_one fun j _ => (mem_matchSet ..).mp (h j)
  rename_i h
  push Not at h
  obtain ⟨j,hj⟩ := h
  apply prod_eq_zero (mem_univ j)
  rw [matched_iff hu] at hj
  rcases hu w.1 (a j) with h|h
  · rw [h,zero_mul]
  rw [h,one_mul]
  exact (hv _ _).resolve_right (fun g => hj ⟨h,g⟩)

omit [Fintype W] in
lemma Bits.pick_count (hu : Bits u) (hv : Bits v) (G : L → L → Prop)
    (B : Fin d → Set L) (w : W × W) :
    selectCount u v (choices G B) w.1 w.2 =
      ((picks G (fun j => withinClass u v (B j) w)).card:ℝ) := by
  have he : (choices G B).filter (fun a => ∀ j, a j ∈ matchSet u v w) =
      picks G (fun j => withinClass u v (B j) w) := by
    ext a
    simp only [choices,mem_inter,selected,allowed,picks_mem,withinClass,mem_filter,mem_univ,
      true_and,forall_and]
    tauto
  unfold selectCount
  simp_rw [hu.word_entry hv w]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

end Subthree.Labels
