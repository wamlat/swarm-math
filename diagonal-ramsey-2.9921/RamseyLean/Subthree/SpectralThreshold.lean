import Subthree.ResponseInput

/-! Choose a nonnegative spectral threshold for the trace budget, including the case of an empty spectrum. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {c a η : ℝ}

def clip (d : I → ℝ) (a : ℝ) (i : I) := max (d i - a) 0

omit [DecidableEq I] in
lemma threshold (d : I → ℝ) (hc : 0 < c) :
    ∃ a : ℝ, 0 ≤ a ∧ ∑ i, clip d a i ≤ c ∧ a * ∑ i, clip d a i = a*c := by
  let F (a : ℝ) := ∑ i, clip d a i
  by_cases hl : F 0 ≤ c
  · exact ⟨0,le_rfl,hl,by simp⟩
  have hu := lt_of_not_ge hl
  have ht : F (F 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    have he : d i ≤ F 0 := by
      apply le_trans _ (single_le_sum (f := clip d 0) (fun _ _ => le_max_right _ _) hi)
      simp [clip]
    exact max_eq_right (sub_nonpos.mpr he)
  have h : Continuous F := by unfold F clip; fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (hc.trans hu).le h.continuousOn
    (show c ∈ Set.Icc (F (F 0)) (F 0) from ⟨ht.trans_le hc.le,hu.le⟩)
  exact ⟨a,ha.1,he.le,congrArg (a * ·) he⟩

omit [Fintype I] [DecidableEq I] in
lemma clip_le (d : I → ℝ) (a : ℝ) (i : I) : d i - clip d a i ≤ a :=
  sub_le_comm.mp (le_max_left _ _)

omit [Fintype I] [DecidableEq I] in
lemma clip_product (d : I → ℝ) (a : ℝ) (i : I) :
    (d i - clip d a i) * clip d a i = a * clip d a i := by
  unfold clip
  rcases le_total (d i-a) 0 with h|h
  · rw [max_eq_right h,mul_zero,mul_zero]
  rw [max_eq_left h,sub_sub_cancel]

end Normal
end Subthree.Ent
