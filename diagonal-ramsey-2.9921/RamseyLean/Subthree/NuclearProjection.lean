import Subthree.Nuclear

/-! Identify the orthogonal kernel using normalized trace norms.
The representative must be chosen within the quotient class. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

theorem small_iff {x : ∀ i, Mats I J i} :
    TraceSmall n x ↔ Tendsto (fun i => nuclear (x i)/(n i:ℝ)) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    filter_upwards [h (ε/2) (half_pos he)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (nuclear_nn _) (Nat.cast_nonneg _))]
    apply lt_of_le_of_lt _ (half_lt_self he)
    rw [trace_iff (by positivity),div_mul_eq_mul_div,one_mul] at hi
    exact hi
  intro h ε he
  filter_upwards [h ε he] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  rw [trace_iff (by positivity),div_mul_eq_mul_div,one_mul]
  exact (le_abs_self _).trans hi.le

theorem projection_kernel (v : Space (Mats I J)) :
    project n v = 0 ↔ ∃ x : Seq (Mats I J), image x = v ∧
      Tendsto (fun i => nuclear (x.val i)/(n i:ℝ)) U (𝓝 0) := by
  simp only [kernel_iff,small_iff]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma factor_nuclear (T : Matrix I J ℝ) (S : Matrix K J ℝ) :
    nuclear (T*Sᵀ) ≤ ‖T‖*‖S‖ := by
  obtain ⟨X,hx,he⟩ := (nuclear_dual (T*Sᵀ)).1
  rw [← he,move_right,Matrix.transpose_transpose]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_left ((hx S).trans_eq (one_mul _))
    (norm_nonneg _))

lemma nuclear_add (T S : Matrix I J ℝ) : nuclear (T+S) ≤ nuclear T + nuclear S := by
  have h := TraceAt.add ((nuclear_dual T).2 1 zero_le_one) ((nuclear_dual S).2 1 zero_le_one)
  rwa [trace_iff zero_le_one,one_mul,one_mul,one_mul] at h

end Subthree.Frob
