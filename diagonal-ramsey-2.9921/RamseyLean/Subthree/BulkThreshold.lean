import Subthree.BulkUpper

/-! Any prescribed inverse polynomial exceptional probability is available at the fourth power of the small scale. -/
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

lemma threshold {H : ℕ → ℝ} (hh : Degree H (1/2)) {l : ℕ} (hl : l < 50) :
    ∀ᶠ n : ℕ in atTop, H n ≤ n * eps n ^ l := by
  have he : 1/2 + -(1/100 : ℝ) * ((100-l : ℕ) : ℝ) < 0 := by
    rw [Nat.cast_sub (by omega : l ≤ 100)]
    have h : (l:ℝ) < 50 := by exact_mod_cast hl
    push_cast
    linarith
  have ht := (hh.mul (eps_degree (100-l))).zero he
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)]
    with n h hn
  apply le_of_mul_le_mul_right _ (pow_pos (eps_pos hn) (100-l))
  rw [mul_assoc (n:ℝ),← pow_add,show l+(100-l) = 100 by omega,eps_n hn]
  exact h.le

lemma cap_threshold {H : ℕ → ℝ} (hh : Degree H (1/2)) (C : ℝ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (H n + log ((n:ℝ)^m))*C ≤ n * eps n ^ 4 := by
  have hm : Slow (fun n : ℕ => log ((n:ℝ)^m)) := by
    simp only [Real.log_pow]
    exact (Slow.constant _).mul slow_log
  exact threshold ((hh.add (hm.degree.weaken (by norm_num))).right (Slow.constant C))
    (by decide)


end Bulk

end Subthree
