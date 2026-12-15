import Subthree.SelectionCoefficient

/-! The four spare powers of epsilon absorb the logarithmic coefficient at the stated entropy budget. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open Rates
variable {n : ℕ} {x y : ℝ}

lemma selection_exponent (hn : 0 < n) (he : 4*(C^2+1)*coefficient C n * eps n ^ 4 ≤ 1)
    (hy : 0 ≤ y) (hb : 0 ≤ B) (hu : B ≤ (n:ℝ)^3) (hd : y ≤ (eps n ^ 6)⁻¹)
    (hx : √(n:ℝ)*x^2 ≤ 4*(C^2+((n:ℝ)^6)⁻¹*B^2)*(coefficient C n*y)) :
    |x| ≤ eps n ^ 20 := by
  have hp := eps_pos hn
  have hk := coeff_pos C n
  have hB : ((n:ℝ)^6)⁻¹*B^2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    simpa only [← pow_mul] using pow_le_pow_left₀ hb hu 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √(n:ℝ))
  apply hx.trans
  apply le_of_mul_le_mul_right _ (pow_pos hp 10)
  rw [← pow_mul, mul_assoc (√(n:ℝ)),← pow_add,show 20*2+10 = 50 by decide,eps_sqrt hn]
  have h : y*eps n ^ 6 ≤ 1 := by
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)] at hd
    exact hd
  calc
    _ ≤ 4*(C^2+1)*(coefficient C n*y)*eps n ^ 10 := by gcongr
    _ = 4*(C^2+1)*coefficient C n * eps n ^ 4 * (y*eps n ^ 6) := by ring
    _ ≤ 1 := (mul_le_of_le_one_right (by positivity) h).trans he


end Ent

end Subthree
