import Subthree.SampleBoxSigns

/-! A bounded table for a clipped kernel can be improved in any bounded direction correlated with its residual. -/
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

def bracket (μ : Weights W) (ν : Weights V) (T H : W → V → ℝ) :=
  μ.mean fun x => ν.mean fun y => H x y * T x y

def risk (μ : Weights W) (ν : Weights V) (K P : W → V → ℝ) :=
  μ.mean fun x => ν.mean fun y => (K x y - P x y)^2

def move (M a : ℝ) (P H : W → V → ℝ) (x : W) (y : V) :=
  clipped M (P x y + a * H x y)

omit [Fintype W] [Fintype V] in
lemma predict_dist {x z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) M) :
    |x - clipped M z| ≤ |x - z| := by
  have he : clipped M x = x := by rw [clipped,min_eq_left hx.2,max_eq_right hx.1]
  simpa only [he] using clip_distance M x z

lemma improve (μ : Weights W) (ν : Weights V) (hK : ∀ x y, K x y ∈ Set.Icc (0:ℝ) M)
    (P : W → V → ℝ) (hH : ∀ x y, |H x y| ≤ B) (a : ℝ) :
    risk μ ν K (move M a P H) ≤ risk μ ν K P -
      2*a * bracket μ ν (K-P) H + a^2*B^2 := by
  have he (x : W) (y : V) :
      (K x y - move M a P H x y)^2 ≤ (K x y - P x y)^2 -
      2*a * (H x y * ((K-P) x y)) + a^2*B^2 := by
    have hl := pow_le_pow_left₀ (abs_nonneg _) (predict_dist
      (z := P x y + a * H x y) (hK x y)) 2
    rw [sq_abs,sq_abs] at hl
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hH x y) 2
    rw [sq_abs] at hu
    apply hl.trans
    simp only [Pi.sub_apply]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  apply (μ.mean_mono fun x => ν.mean_mono (he x)).trans
  simp only [risk,bracket,Weights.mean_add,Weights.mean_sub,Weights.mean_scale,
    Weights.mean_const,le_refl]

end Subthree.Labels.Samples
