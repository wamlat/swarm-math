import Subthree.TailEvent

/-! Optimality bounds both tails in each direction. The same observation works for every direction and threshold. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q p : W → G}

open Coins

theorem Best.one_sided (h : Best μ q a z) (ha : 0 ≤ a)
    {v : G} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    μ.mean (fun i => bit (event v s (noise μ z q) i)) ≤ exp 1 * exp (-(a*s^2)) := by
  let b := event v s (noise μ z q)
  have hc := binary μ z b (a*s^2-1)
  rw [neg_sub,sub_eq_add_neg (1:ℝ),Real.exp_add] at hc
  have ht := h (Observe.join z b)
  have hg := mul_le_mul_of_nonneg_left (event_gain μ q z hv hs) ha
  unfold b at hc ht
  linarith only [hc,ht,hg]

theorem Best.squared (h : Best μ q a z) (ha : 0 ≤ a)
    {v : G} (hv : ‖v‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    Weighted.above μ (fun i => ⟪v,noise μ z q i⟫^2) t ≤
      (2 * exp 1) * exp (-(a*t)) := by
  have h₁ := h.one_sided ha hv (Real.sqrt_nonneg t)
  have h₂ := h.one_sided ha (v := -v) (by simpa using hv) (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt ht] at h₁ h₂
  rw [mul_assoc,two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Weights.mean_add]
  refine μ.mean_mono fun i => ?_
  simp only [event,bit,inner_neg_left,decide_eq_true_eq]
  split_ifs <;> nlinarith [Real.sq_sqrt ht,Real.sqrt_nonneg t]


end Partition

end Quad
end Subthree.Frob
