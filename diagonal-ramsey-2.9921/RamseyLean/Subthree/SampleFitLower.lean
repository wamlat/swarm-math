import Subthree.SampleDirection

/-! Moving a table towards zero compares its residual correlation with the full kernel to its clipped squared error. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}
open Frob.Residual.Retain.Chaos (clipped clipped_mem clip_distance)
variable {K P H : W → V → ℝ} {a ε : ℝ}

def capped (M : ℝ) (K : W → V → ℝ) (x : W) (y : V) := clipped M (K x y)

omit [Fintype W] [Fintype V] in
lemma clip_order {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) M) (x : ℝ) :
    (clipped M x - p)^2 ≤ x * (clipped M x - p) + (-p) * (clipped M x - p) := by
  by_cases h : x < 0
  · rw [clipped,max_eq_left ((min_le_left _ M).trans h.le)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.le hp.1]
  by_cases hu : x ≤ M
  · rw [clipped,min_eq_left hu,max_eq_right (not_lt.mp h)]
    exact le_of_eq (by ring)
  rw [clipped,min_eq_right (not_le.mp hu).le,max_eq_right (hp.1.trans hp.2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (not_le.mp hu).le) (sub_nonneg.mpr hp.2)]

lemma fit_lower (μ : Weights W) (ν : Weights V) (K : W → V → ℝ)
    (hP : ∀ x y, P x y ∈ Set.Icc (0:ℝ) M) :
    risk μ ν (capped M K) P ≤ bracket μ ν (capped M K-P) K +
      bracket μ ν (capped M K-P) (-P) := by
  have he := μ.mean_mono fun x => ν.mean_mono fun y => clip_order (hP x y) (K x y)
  simpa only [Weights.mean_add,risk,bracket,Pi.sub_apply,Pi.neg_apply,capped] using he

lemma shrink_bound (hM : 0 ≤ M) (K : W → V → ℝ) (hP : ∀ x y, P x y ∈ Set.Icc (0:ℝ) M)
    (ha : 0 < a) {b : ℝ} (hp : risk μ ν (capped M K) P ≤ b+a^2)
    (hl : b-a^2 ≤ risk μ ν (capped M K) (move M a P (-P))) :
    risk μ ν (capped M K) P ≤ bracket μ ν (capped M K-P) K + a*(2+M^2) := by
  apply (fit_lower μ ν K hP).trans
  refine add_le_add_right (direction_bound (fun _ _ => clipped_mem hM _) ?_ ha hp hl) _
  intro x y
  rw [Pi.neg_apply,Pi.neg_apply,abs_neg,abs_of_nonneg (hP x y).1]
  exact (hP x y).2

end Subthree.Labels.Samples
