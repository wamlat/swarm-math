import Subthree.BulkParts

/-! Recover the two-sided bound for the centered statistic from two one-sided tests and a lower bound on the row mass. -/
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

lemma centered_small (he : 0 < e) (hm : M ∈ Set.Icc (0:ℝ) 1) (hm' : 3*e ≤ M)
    {x y z : ℝ} (hx : x = M*(z+b)) (hy : b = x+y)
    (hb : |b| ≤ e^4) (h₁ : x ≤ e^4) (h₂ : y ≤ e^4) :
    |z| ≤ e^3 := by
  have ht : |M*b| ≤ e^4 := by
    rw [abs_mul,abs_of_nonneg hm.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans hb
  have h : |x| ≤ 2*e^4 :=
    abs_le.mpr ⟨by linarith only [hy,h₂,(abs_le.mp hb).1],by linarith only [h₁,pow_nonneg he.le 4]⟩
  apply le_of_mul_le_mul_left _ ((by positivity : 0 < 3*e).trans_le hm')
  rw [← abs_of_nonneg hm.1,← abs_mul,abs_of_nonneg hm.1,
    show M*z = x - M*b by rw [hx,mul_add,add_sub_cancel_right]]
  apply (abs_sub _ _).trans
  apply (add_le_add h ht).trans
  rw [show 2*e^4 + e^4 = 3*e*e^3 by ring]
  exact mul_le_mul_of_nonneg_right hm' (by positivity)

lemma eps_margin (hξ : 0 < ξ) : ∀ᶠ n in atTop, 3*eps n ≤ ξ := by
  have ht := ((eps_degree 1).scale 3).zero (by norm_num)
  simpa only [pow_one] using ht.eventually (ge_mem_nhds hξ)


end Bulk

end Subthree
