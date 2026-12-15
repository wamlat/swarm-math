import Subthree.EnergyPartition

/-! Revealing a one-sided tail permits a constant correction to the predictor on that event. -/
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

def event (v : G) (s : ℝ) (r : W → G) (i : W) := decide (s < ⟪v,r i⟫)

lemma event_gain (μ : Weights W) (q : W → G) (z : W → W)
    {v : G} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    s^2 * μ.mean (fun i => bit (event v s (noise μ z q) i)) ≤
      energy μ q (Observe.join z (event v s (noise μ z q))) - energy μ q z := by
  let b := event v s (noise μ z q)
  let p (i : W) := if b i then s • v else 0
  have hp : Known (Observe.join z b) p := by
    intro i j he
    simp only [p,join_known z b i j he]
  apply le_trans _ (gain_test μ q (join_finer z b) hp)
  rw [← Weights.mean_scale]
  refine μ.mean_mono fun i => ?_
  by_cases h : s < ⟪v,noise μ z q i⟫
  · have hl : ‖s • v‖ ≤ s := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact mul_le_of_le_one_right hs hv
    simp only [bit,p,b,event,decide_eq_true_eq,h,ite_true,mul_one,real_inner_smul_left]
    nlinarith only [mul_le_mul_of_nonneg_left h.le hs,pow_le_pow_left₀ (norm_nonneg _) hl 2]
  simp [bit,p,b,event,h]


end Partition

end Quad
end Subthree.Frob
