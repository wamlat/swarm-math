import Subthree.WordHoles

/-! Each fixed pair of slots leaves the other coordinates free. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma violation_sum (G : L → L → Prop) (i j : Fin (e+2)) :
    (∑ a, violation G i j a) ≤ (Fintype.card L:ℝ)^e * holes G := by
  by_cases h : j = i
  · subst j
    simp only [violation,ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero]
    exact mul_nonneg (by positivity) (holes_nn _)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [slot_sum _ i,slot_sum _ k]
  have he (a : Fin e → L) (x y : L) :
      violation G i (i.succAbove k) (putSlot (putSlot a k y) i x) =
        if G x y then 0 else 1 := by
    simp only [violation,putSlot,and_iff_right (i.succAbove_ne k).symm,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,ite_not]
  simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [sum_comm]
  exact le_rfl

lemma omitted_card (G : L → L → Prop) (e : ℕ) :
    ((omitted G (e+2)).card : ℝ) ≤ ↑(e+2)^2 * ((Fintype.card L:ℝ)^e * holes G) := by
  rw [omitted,← sum_boole]
  apply (sum_le_sum (s := univ) fun a _ => count_faults G a).trans
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset (Fin (e+2))))
    (f := fun a j => violation G _ j a)]
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => violation_sum (e := e) G i j
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc] using hh

end Subthree.Labels
