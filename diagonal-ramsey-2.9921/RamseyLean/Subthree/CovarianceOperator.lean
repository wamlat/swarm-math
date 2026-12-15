import Subthree.WeightedCovariance

/-! Multiplying each weighted two-slot moment by the square root of
n gives an operator bound independent of the number of coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma op_by_inner (A : Matrix I J ℝ) (hc : 0 ≤ C)
    (h : ∀ (v : Vec J) (u : Vec I),
      ⟪A*v,u⟫^2 ≤ (C * ‖v‖)^2 * ‖u‖^2) : Op A C := by
  apply op_of_cols hc
  intro v
  rcases (norm_nonneg (A*v)).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (by positivity)
  have he := h v (A*v)
  rw [real_inner_self_eq_norm_sq,pow_two (‖A*v‖^2)] at he
  exact le_of_sq_le_sq (le_of_mul_le_mul_right he (pow_pos hp _)) (by positivity)

lemma SG.direction (h : SG μ x n k C) (v : Vec I) :
    μ.mean (fun w => ⟪x w,v⟫^2) ≤ (C/√(n:ℝ))*‖v‖^2 := by
  simpa only [real_inner_comm (x _) v] using h.covariance v

lemma SG.scaled (h : SG μ x n k C) (f : W → ℝ) (hd : 0 ≤ D) (hf : ∀ w, |f w| ≤ D) :
    Op (√(n:ℝ) • cov μ x f) (D*C) := by
  have hc := zero_le_one.trans h.one
  have hn : 0 < √(n:ℝ) := by exact Real.sqrt_pos.2 (by exact_mod_cast h.power)
  apply op_by_inner _ (mul_nonneg hd hc)
  intro v u
  rw [Matrix.smul_mul,real_inner_smul_left,cov_form,mul_pow]
  apply (mul_le_mul_of_nonneg_left (masked_cs μ (fun w => ⟪x w,u⟫)
    (fun w => ⟪x w,v⟫) f hf) (sq_nonneg _)).trans
  have hu := mul_le_mul_of_nonneg_left (h.direction u) (sq_nonneg D)
  have hm := mul_le_mul hu (h.direction v) (μ.mean_nonneg fun _ => sq_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq
  field_simp

end Quad
end Subthree.Frob
