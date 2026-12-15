import Subthree.BulkScore

/-! Keep only the powers needed for a vanishing error in the quadratic estimate. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

def slack (e : ℝ) (X Y E : W → V → ℝ) (i : W) (y : V) :=
  (e^2+e^2)*(X i y)^2 + (1+(e^2)⁻¹)*(X i y-Y i y)^2 + E i y

lemma slack_mean (σ : Weights W) (ν : Weights V) (X Y E : W → V → ℝ) (e : ℝ) :
    avg σ ν (slack e X Y E) =
      (e^2+e^2)*Mixed.err σ ν X +
      (1+(e^2)⁻¹)*Mixed.err σ ν (fun i y => X i y-Y i y) + avg σ ν E := by
  unfold slack
  simp only [avg,Mixed.err,Weights.mean_add,Weights.mean_scale]

lemma slack_sum (he : e ∈ Set.Ioc (0:ℝ) 1) (hk : 0 ≤ K)
    (hx : n * Mixed.err σ ν X ≤ K)
    (hy : n * Mixed.err σ ν (fun i y => X i y-Y i y) ≤ K*e^4)
    (hz : n * avg σ ν E ≤ K*e^2) :
    n * avg σ ν (slack e X Y E) ≤ 5*K*e^2 := by
  have hp := he.1
  rw [slack_mean,mul_add,mul_add,mul_left_comm n (e^2+e^2),mul_left_comm n (1+_)]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))) hz).trans
  have he' : e^4 ≤ e^2 := pow_le_pow_of_le_one hp.le he.2 (by decide)
  rw [add_mul (1:ℝ),one_mul,show (e^2)⁻¹*(K*e^4) = K*e^2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left he' hk]


end Bulk

end Subthree
