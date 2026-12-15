import Subthree.RunAveraging

/-! With diffuse atom weights, changing the diagonal costs at most the largest atom times the cap. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

lemma rect_diagonal {K T : W → W → ℝ} {A : Finset W}
    (hk : ∀ i, 0 ≤ K i i) (ht : ∀ i, T i i ≤ M)
    (he : ∀ i w, i ≠ w → T i w = K i w) (hm : 0 ≤ M) (hd : 0 ≤ d)
    (ha : ∀ w, μ.mass w ≤ d) :
    rect μ μ T A B ≤ rect μ μ K A B + M*d := by
  have hr (i : W) : ∑ w ∈ B, μ.mass i * μ.mass w * T i w ≤
      (∑ w ∈ B, μ.mass i * μ.mass w * K i w) + μ.mass i * (M*d) := by
    have hf (w : W) : μ.mass i * μ.mass w * T i w ≤
        μ.mass i * μ.mass w * K i w + (if i = w then μ.mass i * (M*d) else 0) := by
      by_cases hi : i = w
      · subst w
        rw [ite_eq_left rfl]
        apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (μ.nonneg i) (μ.nonneg i)) (hk i))
        rw [mul_assoc, mul_comm (μ.mass i) (T i i)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ht i) (ha i) (μ.nonneg i) hm) (μ.nonneg i)
      rw [he i w hi,ite_eq_right hi,add_zero]
    have h := sum_le_sum (s := B) (fun w _ => hf w)
    rw [sum_add_distrib,sum_ite_eq] at h
    exact h.trans (by split <;> simp [mul_nonneg (μ.nonneg i) (mul_nonneg hm hd)])
  have h := sum_le_sum (s := A) (fun i _ => hr i)
  rw [sum_add_distrib,← sum_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hm hd) (mass_le μ A)))


end Averaging

end Subthree
