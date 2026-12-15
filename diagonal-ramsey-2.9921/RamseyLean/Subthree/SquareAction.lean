import Subthree.SupportedSeparate

/-! Subgaussian directions bound the norm of each row after dividing out the square root of its mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

variable {ν : Weights V} {z : V → Vec I}

lemma SG.cross (hx : SG μ x n k C) (hz : SG ν z n m D) (w : W) :
    ν.mean (fun v => (⟪x w,z v⟫^2)^2) ≤ (D*2*C)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hx.power
  have hd := zero_le_one.trans hz.one
  simp only [← pow_mul,real_inner_comm (z _) (x w)]
  apply (hz.directions (x w) 2).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_ofNat,div_le_iff₀ (by positivity),mul_assoc (D*2)]
  exact mul_le_mul_of_nonneg_left (hx.length _) (by positivity)

lemma SG.action (hx : SG μ x n k C) (hz : SG ν z n m D) (w : W) (a : Vec V) :
    |((features μ x x * (features ν z z)ᵀ) * a) w ()| ≤
      (D * 2 * C * ‖a‖) * √(μ.mass w) := by
  have hc := zero_le_one.trans hx.one
  have hd := zero_le_one.trans hz.one
  let r := fun v => √(ν.mass v) * ⟪x w,z v⟫^2
  have hr : ∑ v, (r v)^2 ≤ (D*2*C)^2 := by
    simpa only [r,mul_pow (√_),Real.sq_sqrt (ν.nonneg _),Weights.mean] using hx.cross hz w
  have he : ((features μ x x * (features ν z z)ᵀ) * a) w () =
      √(μ.mass w) * ∑ v, r v * a v () := by
    rw [Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply,← mul_assoc (√(μ.mass w)),show r v = √(ν.mass v) * ⟪x w,z v⟫^2 from rfl,pow_two,← feature_sum,mul_sum,mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [feature_entry,Matrix.transpose_apply,feature_entry,mul_mul_mul_comm,mul_assoc]
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,squares]
  exact (sum_mul_sq_le_sq_mul_sq univ r (fun v => a v ())).trans
    (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => sq_nonneg _))

end Quad
end Subthree.Frob
