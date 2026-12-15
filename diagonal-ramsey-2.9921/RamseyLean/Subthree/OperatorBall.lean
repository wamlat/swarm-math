import Subthree.ConditionalCounts

/-! Metric projection onto an operator norm ball. The variational
inequality controls the trace pairing of the residual uniformly over
the entire ball, even for tests of unbounded Frobenius norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma closed_ball (c : ℝ) : IsClosed {A : Matrix I J ℝ | Op A c} := by
  apply isClosed_of_closure_subset
  intro A h K _ X
  have hs : IsClosed {B : Matrix I J ℝ | ‖B * X‖ ≤ c*‖X‖} :=
    isClosed_le (continuous_id.matrix_mul continuous_const).norm continuous_const
  exact closure_minimal (fun B (hB : Op B c) => hB X) hs h

lemma convex_ball (c : ℝ) : Convex ℝ {A : Matrix I J ℝ | Op A c} := by
  intro A hA B hB a b ha hb hab K _ X
  have he := Op.add (Op.smul hA a) (Op.smul hB b) X
  rwa [abs_of_nonneg ha,abs_of_nonneg hb,← add_mul,hab,one_mul] at he

lemma zero_ball {c : ℝ} (hc : 0 ≤ c) : Op (0 : Matrix I J ℝ) c := by
  intro _ _ X
  rw [Matrix.zero_mul,norm_zero]
  exact mul_nonneg hc (norm_nonneg _)

theorem best_approx (A : Matrix I J ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : Matrix I J ℝ, Op B c ∧ ‖B‖ ≤ ‖A‖ ∧ ‖B‖^2 ≤ ⟪A,B⟫ ∧
      ∀ X, Op X c → |⟪A-B,X⟫| ≤ ⟪A,B⟫ := by
  obtain ⟨B,hB,h⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := {X : Matrix I J ℝ | Op X c}) ⟨0,zero_ball hc⟩ (closed_ball c).isComplete (convex_ball c) A
  have he := (norm_eq_iInf_iff_real_inner_le_zero (K := {X : Matrix I J ℝ | Op X c})
    (u := A) (v := B) (convex_ball c) hB).mp h
  have h0 := he 0 (zero_ball hc)
  rw [zero_sub,inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,
    neg_nonpos,sub_nonneg] at h0
  refine ⟨B,hB,?_,h0,?_⟩
  · rcases (norm_nonneg B).eq_or_lt with hz|hp
    · exact hz.symm.trans_le (norm_nonneg _)
    apply le_of_mul_le_mul_right _ hp
    rw [← pow_two]
    exact h0.trans (inner_le _ _)
  intro X hx
  have h₁ := he X hx
  have hneg : Op (-X) c := by
    intro K _ Y
    rw [Matrix.neg_mul,norm_neg]
    exact hx Y
  have h₂ := he (-X) hneg
  rw [inner_sub_right,inner_sub_left A B B,real_inner_self_eq_norm_sq] at h₁ h₂
  rw [inner_neg_right] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂,sq_nonneg ‖B‖],by linarith only [h₁,sq_nonneg ‖B‖]⟩

end Subthree.Frob
