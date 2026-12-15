import Subthree.TraceKernel

/-! A maximizing test for a matrix with orthogonal columns. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma trace_bound (T : Matrix I J ℝ) {c : ℝ} (hc : 0 ≤ c) :
    TraceAt T c (c * ∑ j, √((Tᵀ*T) j j)) := by
  intro X hx
  have ho : Op (Xᵀ*X) (c*c) := Op.trans (Op.transpose hx hc) hc hx
  rw [inner_entries,sum_comm,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  have he : (Xᵀ*X) j j ≤ c^2 := by
    rw [pow_two]
    exact (le_abs_self _).trans (Op.entry ho j j)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,col_norm,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_comm (c^2)]
  rw [col_norm] at he
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => T i j) (fun i => X i j)).trans
    (mul_le_mul_of_nonneg_left he (sum_nonneg fun _ _ => sq_nonneg _))

lemma sqrt_test {x : ℝ} (hx : 0 ≤ x) :
    x * (√x)⁻¹ = √x ∧ |(√x)⁻¹ * x * (√x)⁻¹| ≤ 1 := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he]
  have h : 0 < √x := Real.sqrt_pos.mpr hp
  have he : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv,div_eq_iff h.ne',Real.mul_self_sqrt hx]
  rw [mul_comm _ x,he,mul_inv_cancel₀ h.ne',abs_one]
  exact ⟨rfl,le_rfl⟩

variable [DecidableEq J]

theorem polar_test {T : Matrix I J ℝ} {d : J → ℝ}
    (hd : Tᵀ*T = Matrix.diagonal d) (hp : ∀ i, 0 ≤ d i) :
    ∃ X : Matrix I J ℝ, Op X 1 ∧ ⟪T,X⟫ = ∑ i, √(d i) := by
  let e i := (√(d i))⁻¹
  refine ⟨T*Matrix.diagonal e,?_,?_⟩
  · have h : Op ((T*Matrix.diagonal e)ᵀ*(T*Matrix.diagonal e)) 1 := by
      rw [scaled_gram hd]
      exact Op.diag zero_le_one (fun j => (sqrt_test (hp j)).2)
    intro K _ Y
    simpa only [Real.sqrt_one] using Op.of_gram zero_le_one h Y
  rw [inner_trace,← Matrix.mul_assoc,hd,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  exact sum_congr rfl fun i _ => (sqrt_test (hp i)).1

end Subthree.Frob
