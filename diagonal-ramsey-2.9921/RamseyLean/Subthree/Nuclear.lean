import Subthree.PolarTest

/-! The trace norm is the sum of singular values. Its dual formula
here applies also to rectangular matrices with zero singular values. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def nuclear (T : Matrix I J ℝ) := sSup {r : ℝ | ∃ X, Op X 1 ∧ ⟪T,X⟫ = r}

lemma orth_inner [DecidableEq J] {Q : Matrix J J ℝ} (hq : Orth Q) (T X : Matrix I J ℝ) :
    ⟪T*Q,X*Q⟫ = ⟪T,X⟫ := by
  rw [move_right,Matrix.mul_assoc,hq.right,Matrix.mul_one]

lemma test_rotated [DecidableEq J] {Q : Matrix J J ℝ} {T : Matrix I J ℝ} {d : J → ℝ}
    (hq : Orth Q) (hd : (T*Q)ᵀ*(T*Q) = Matrix.diagonal d)
    (hp : ∀ i, 0 ≤ d i) :
    (∃ X, Op X 1 ∧ ⟪T,X⟫ = ∑ j, √(d j)) ∧
      ∀ c : ℝ, 0 ≤ c → TraceAt T c (c * ∑ j, √(d j)) := by
  obtain ⟨Y,hy,he⟩ := polar_test hd hp
  constructor
  · refine ⟨Y*Qᵀ,?_,?_⟩
    · intro K _ X
      simpa only [one_mul] using Op.trans hy zero_le_one hq.transpose.isometry X
    rwa [move_right] at he
  intro c hc X hx
  have ho : Op (X*Q) c := by
    intro K _ V
    simpa only [mul_one] using Op.trans hx hc hq.isometry V
  have h := trace_bound (T*Q) hc (X*Q) ho
  rw [orth_inner hq,hd] at h
  simpa only [Matrix.diagonal_apply_eq] using h

theorem nuclear_sum [DecidableEq J] {Q : Matrix J J ℝ} {T : Matrix I J ℝ} {d : J → ℝ}
    (hq : Orth Q) (hd : (T*Q)ᵀ*(T*Q) = Matrix.diagonal d) (hp : ∀ i, 0 ≤ d i) :
    nuclear T = ∑ j, √(d j) := by
  obtain ⟨ha,hb⟩ := test_rotated hq hd hp
  apply IsGreatest.csSup_eq
  refine ⟨ha,?_⟩
  rintro _ ⟨X,hx,rfl⟩
  exact (le_abs_self _).trans ((hb 1 zero_le_one X hx).trans_eq (one_mul _))

theorem nuclear_dual (T : Matrix I J ℝ) :
    (∃ X, Op X 1 ∧ ⟪T,X⟫ = nuclear T) ∧ ∀ c : ℝ, 0 ≤ c → TraceAt T c (c*nuclear T) := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  rw [nuclear_sum hq hd hp]
  exact test_rotated hq hd hp

lemma nuclear_nn (T : Matrix I J ℝ) : 0 ≤ nuclear T := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  rw [nuclear_sum hq hd hp]
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma trace_iff {T : Matrix I J ℝ} {c e : ℝ} (hc : 0 ≤ c) :
    TraceAt T c e ↔ c*nuclear T ≤ e := by
  obtain ⟨⟨X,hx,he⟩,hu⟩ := nuclear_dual T
  constructor
  · intro h
    have ho : Op (c • X) c := by
      intro K _ V
      simpa only [abs_of_nonneg hc,mul_one] using Op.smul hx c V
    have ht := (le_abs_self _).trans (h _ ho)
    rwa [real_inner_smul_right,he] at ht
  exact fun h X hx => (hu c hc X hx).trans h

end Subthree.Frob
