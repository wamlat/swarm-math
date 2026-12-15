import Subthree.LineWeights

/-! A new sample in any one input slot limits the chance of a repeated prediction. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

lemma Lines.input (h : Lines w) (l : L) (a : Fin d → Option L) (i : Fin d) :
    ∑ z : L, prediction w l (Function.update a i (some z)) ≤ 1 := by
  by_cases ha : ∃ (z : L) (b : Fin d → L), some ∘ b = Function.update a i (some z)
  · obtain ⟨z,b,hb⟩ := ha
    have he (v : L) :
        prediction w l (Function.update a i (some v)) =
          w (Function.update (Observe.cons l b) i.succ v) := by
      have hu : Observe.cons l (Function.update b i v) =
          Function.update (Observe.cons l b) i.succ v := by
        ext j
        cases j using Fin.cases with
        | zero => simp [Observe.cons,Ne.symm (Fin.succ_ne_zero i)]
        | succ j => by_cases hj : j = i <;> simp [Observe.cons,hj]
      rw [← hu,← prediction_hit w l (Function.update b i v),Function.comp_update,hb,Function.update_idem]
    simpa only [he] using h.bound (Observe.cons l b) i.succ
  have he (v : L) := prediction_null w l (a := Function.update a i (some v))
    (fun ⟨b,hb⟩ => ha ⟨v,b,hb⟩)
  simp [he]

lemma Lines.input_mean (h : Lines w) (hf : Family μ u n k C) (x : W)
    (l : L) (a : Fin d → Option L) (i : Fin d) :
    ((readLabel hf x).mean fun y => prediction w l (Function.update a i y)) ≤
      1 / capacity n k := by
  have hn : ¬ ∃ b, some ∘ b = Function.update a i none := by
    rintro ⟨b,hb⟩
    simpa using congrFun hb i
  rw [Weights.mean,Fintype.sum_option,prediction_null _ _ hn,mul_zero,zero_add]
  apply le_trans _ (mul_le_of_le_one_right (div_nonneg zero_le_one (capacity_pos hf).le)
    (h.input l a i))
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hf.one x z) (capacity_pos hf).le) (h.prediction_pos l _)

end Subthree.Labels
