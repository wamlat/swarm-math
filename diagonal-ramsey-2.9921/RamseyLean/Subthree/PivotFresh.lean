import Subthree.PivotCube

/-! Mean square estimates for one and two independent new rows against a bounded column weight. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def oneCost (u δ c t : ℝ) := t^2 * cost u δ c
def twoCost (u δ c t : ℝ) :=
  t^4 * momentBound (rate u δ c / (2/c)) (2*exp 1) 3

lemma fresh_one (h : Input μ ν L n r u δ c) (hw : ∀ y, |w y| ≤ b) (t : ℝ) :
    μ.mean (fun v => (ν.mean fun y => w y * bump L r t v y)^2) ≤
      b^2 * oneCost u δ c t / r^2 := by
  have he (v : W) (y : V) : w y * bump L r t v y = t/r * (L v y * w y) := by
    unfold bump
    ring
  have hb : energy ν w ≤ b^2 := by
    apply ν.mean_le
    intro y
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw y) 2
  simp_rw [he,Weights.mean_scale]
  change energy μ (fun v => t/r * action ν L w v) ≤ _
  rw [energy_mul]
  apply (mul_le_mul_of_nonneg_left ((h.op w).trans
    (mul_le_mul_of_nonneg_left hb h.budget.le)) (sq_nonneg (t/r))).trans_eq
  rw [oneCost,div_pow]
  ring

lemma fresh_two (h : Input μ ν L n r u δ c) (hw : ∀ y, |w y| ≤ b) (t : ℝ) :
    μ.mean (fun v => μ.mean fun j =>
      energy μ (action ν L (fun y => w y * bump L r t v y * bump L r t j y))) ≤
      b^2 * twoCost u δ c t / r := by
  have hr := h.power.trans_le h.low
  rw [two_exact μ ν L hr]
  have he (y z : V) (x : ℝ) : w y * w z * x^3 ≤ b^2 * |x|^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow,pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hw y) (hw z) (abs_nonneg _) ((abs_nonneg _).trans (hw y))) (by positivity)
  apply (mul_le_mul_of_nonneg_left (ν.avg_mono
    (fun y z => he y z (gram μ (flip L) r y z))) (by positivity : 0 ≤ t^4/r)).trans
  rw [Weights.avg_scale]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.control.2.tail.avg h.rate_pos 3) (sq_nonneg b)) (by positivity : 0 ≤ t^4/r)).trans_eq
  unfold twoCost
  ring

end Pivot
end Subthree.Weighted

