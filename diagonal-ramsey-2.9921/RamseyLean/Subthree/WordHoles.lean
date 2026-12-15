import Subthree.SamplePrediction

/-! The number of excluded words is controlled by the total number of forbidden ordered pairs. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

def holes (G : L → L → Prop) := ∑ l, ∑ q, if G l q then (0:ℝ) else 1

def omitted (G : L → L → Prop) (d : ℕ) :=
  univ.filter fun a : Fin d → L => ¬fits G a

def violation (G : L → L → Prop) (i j : Fin d) (a : Fin d → L) : ℝ :=
  if i ≠ j ∧ ¬G (a i) (a j) then 1 else 0

lemma holes_nn (G : L → L → Prop) : 0 ≤ holes G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype L] in
lemma count_faults (G : L → L → Prop) (a : Fin d → L) :
    (if ¬fits G a then (1:ℝ) else 0) ≤ ∑ i, ∑ j, violation G i j a := by
  have hp (i j) : 0 ≤ violation G i j a := by unfold violation; split <;> norm_num
  split
  · rename_i h
    unfold fits at h
    push Not at h
    obtain ⟨i,j,hi,hj⟩ := h
    have ht : violation G i j a = 1 := ite_eq_left ⟨hi,hj⟩
    rw [← ht]
    exact (single_le_sum (f := fun k => violation G i k a)
      (fun _ _ => hp _ _) (mem_univ j)).trans (single_le_sum
      (f := fun k => ∑ l, violation G k l a) (fun _ _ => sum_nonneg fun _ _ => hp _ _)
      (mem_univ i))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _

end Subthree.Labels
