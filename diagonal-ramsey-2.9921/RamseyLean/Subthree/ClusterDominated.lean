import Subthree.ClusterCopies

/-! The estimates hold for arbitrary restrictions of the individual copies. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

theorem Family.repeated [DecidableEq L] (hf : Family μ u n k C)
    (A : Type) [Fintype A] [Nonempty A] :
    Family μ (repeatList A u) n (Fintype.card A*k) (Fintype.card A*C) := by
  have ha : 0 < Fintype.card A := Fintype.card_pos
  have ha' : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast ha
  have hc := hf.constant
  refine ⟨hf.power,Nat.mul_pos ha hf.width,by positivity,?_,fun _ _ => hf.nonneg _ _,
    fun _ _ => hf.one _ _,fun l => (hf.rare l.1).trans ?_,?_,repeat_tails A hf⟩
  · rw [Fintype.card_prod,Nat.mul_comm (Fintype.card L),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hf.size
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hc.le ha') (Nat.cast_nonneg _)
  intro x
  rw [Fintype.sum_prod_type,Nat.mul_assoc,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,repeatList,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.length x) (Nat.cast_nonneg _)

theorem Family.copies [DecidableEq L] [Nonempty A] (hf : Family μ u n k C)
    {b : W → L × A → ℝ} (h : ∀ x l, 0 ≤ b x l ∧ b x l ≤ u x l.1) :
    Family μ b n (Fintype.card A*k) (Fintype.card A*C) := Padded.dominated (hf.repeated A) h

end Subthree.Labels
