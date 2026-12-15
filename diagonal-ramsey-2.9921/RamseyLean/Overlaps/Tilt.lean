module

public import Overlaps.Averages
public import Overlaps.AllPowers

/-! The overlap Gram matrices and the exact effect of a change of measure. -/

@[expose] public section
noncomputable section
open Finset
namespace Overlaps.Weights
variable {ι κ : Type*} [Fintype κ] (ν : Weights κ) (H : ι → κ → ℝ)

def cov (i v : ι) :=
  ν.mean (fun y => (H i y - ν.mean (H i)) * (H v y - ν.mean (H v)))

def excess (p β : ℝ) (i : ι) := ν.mean (H i) - p - β

def overlap (n : ℕ) (p β : ℝ) (i v : ι) :=
  ((n:ℝ)/(β*(p+2*β))) * ν.cov H i v

def multiplier (p β : ℝ) (i v : ι) :=
  β*(p+2*β)/(ν.excess H p β i * ν.mean (H v))

lemma cov_gram [Fintype ι] : Gram (ν.cov H) :=
  gram_weighted ν.mass ν.nonneg (fun i y => H i y - ν.mean (H i))

lemma overlap_gram [Fintype ι] (n : ℕ) {p β : ℝ} (hp : 0 ≤ p) (hb : 0 < β) :
    Gram (ν.overlap H n p β) :=
  (ν.cov_gram H).scale (by positivity : 0 ≤ (n:ℝ)/(β*(p+2*β)))

lemma cov_eq (i v : ι) :
    ν.cov H i v = ν.mean (fun y => H i y * H v y) - ν.mean (H i) * ν.mean (H v) := by
  unfold cov
  simp only [mul_sub, sub_mul, mean_sub, mean_right, mean_scale, mean_const]
  ring

def density (v : ι) (θ : ℝ) (y : κ) := 1-θ + (θ/ν.mean (H v))*H v y

lemma density_mean {v : ι} (hv : 0 < ν.mean (H v)) (θ : ℝ) :
    ν.mean (ν.density H v θ) = 1 := by
  unfold density
  rw [mean_add, mean_const, mean_scale, div_mul_cancel₀ _ hv.ne']
  ring

def tilt (v : ι) (θ : ℝ) (hv : 0 < ν.mean (H v)) (hH : ∀ y, 0 ≤ H v y)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Weights κ where
  mass y := ν.mass y * ν.density H v θ y
  nonneg y := mul_nonneg (ν.nonneg y)
    (add_nonneg (sub_nonneg.mpr h1) (mul_nonneg (div_nonneg h0 hv.le) (hH y)))
  total := ν.density_mean H hv θ

variable {v : ι} {θ : ℝ} (hv : 0 < ν.mean (H v)) (hH : ∀ y, 0 ≤ H v y)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1)

lemma tilt_support (y : κ) (hy : H v y = 0) :
    (ν.tilt H v 1 hv hH zero_le_one le_rfl).mass y = 0 := by
  simp [tilt, density, hy]

lemma tilt_mean (i : ι) :
    (ν.tilt H v θ hv hH h0 h1).mean (H i) =
    ν.mean (H i) + θ * ν.cov H i v / ν.mean (H v) := by
  have e : (ν.tilt H v θ hv hH h0 h1).mean (H i) =
      ν.mean (fun y => (1-θ) * H i y + (θ/ν.mean (H v)) * (H i y * H v y)) := by
    unfold mean tilt density
    apply sum_congr rfl
    intro y _
    dsimp [mean]
    ring
  rw [e, mean_add, mean_scale, mean_scale, cov_eq]
  field_simp
  ring

/-- For any row of positive starting weight, the gain is exactly D, even
when the new excess is negative. -/
lemma tilt_gain (i : ι) {n : ℕ} (hn : 0 < n) {p β : ℝ} (hp : 0 ≤ p)
    (hb : 0 < β) (hi : 0 < ν.excess H p β i) :
    (max ((ν.tilt H v θ hv hH h0 h1).excess H p β i) 0)^n =
      (ν.excess H p β i)^n *
        truncPower n (θ * ν.multiplier H p β i v * ν.overlap H n p β i v) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < p + 2*β := by positivity
  rw [truncPower, ← mul_pow, mul_max_of_nonneg _ _ hi.le, mul_zero]
  have h : (ν.tilt H v θ hv hH h0 h1).excess H p β i =
      ν.excess H p β i + θ * ν.cov H i v / ν.mean (H v) := by
    unfold excess
    rw [ν.tilt_mean H hv hH h0 h1]
    ring
  rw [h]
  congr 2
  unfold multiplier overlap
  field_simp

/-- Control of the two shift ratios controls the multiplicative error. -/
lemma multiplier_close {p β τ : ℝ} {i : ι} (hp : 0 ≤ p) (hb : 0 < β)
    (hi : 0 < ν.excess H p β i) (hj : 0 < ν.excess H p β v)
    (hri : |β/ν.excess H p β i - 1| ≤ τ) (hrv : |β/ν.excess H p β v - 1| ≤ τ) :
    |ν.multiplier H p β i v - 1| ≤ 3*τ := by
  have he : ν.mean (H v) = p + β + ν.excess H p β v := by unfold excess; ring
  have hv' : 0 < ν.mean (H v) := by linarith
  have ht := (abs_nonneg _).trans hri
  have ha : (p+2*β)/ν.mean (H v) ≤ 2 := (div_le_iff₀ hv').mpr (by linarith)
  have hb' : ν.excess H p β v/ν.mean (H v) ≤ 1 := (div_le_iff₀ hv').mpr (by linarith)
  have identity : ν.multiplier H p β i v - 1 =
      (β/ν.excess H p β i - 1) * ((p+2*β)/ν.mean (H v)) +
      (β/ν.excess H p β v - 1) * (ν.excess H p β v/ν.mean (H v)) := by
    unfold multiplier
    field_simp
    rw [he]
    ring
  rw [identity]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < (p+2*β)/ν.mean (H v) by positivity),
    abs_of_pos (div_pos hj hv')]
  linarith only [mul_le_mul hri ha (by positivity) ht, mul_le_mul hrv hb' (by positivity) ht]

end Overlaps.Weights
