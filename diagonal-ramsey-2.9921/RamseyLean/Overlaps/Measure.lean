module

public import Overlaps.Dominance

/-! From an ordinary maximum over probabilities to the normalized
comparison on directions. The other measure stays fixed. -/

@[expose] public section
noncomputable section
namespace Overlaps.Weights
open Real Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : Weights ι) (ν : Weights κ)

def powerSum (p : ℝ) := ∑ y, (ν.mass y)^p

lemma powerSum_pos (p : ℝ) : 0 < ν.powerSum p := by
  have h : ∃ y, 0 < ν.mass y := by
    by_contra! e
    have hh := sum_nonpos (s := univ) (fun y _ => e y)
    rw [ν.total] at hh
    norm_num at hh
  obtain ⟨y,hy⟩ := h
  exact sum_pos' (fun z _ => rpow_nonneg (ν.nonneg z) p)
    ⟨y, mem_univ y, rpow_pos_of_pos hy _⟩

/-- The measure denoted by γ in the manuscript. -/
def escort (p : ℝ) : Weights κ where
  mass y := ν.mass y ^ p / ν.powerSum p
  nonneg y := div_nonneg (rpow_nonneg (ν.nonneg _) p) (ν.powerSum_pos p).le
  total := by
    rw [← sum_div]
    exact div_self (ν.powerSum_pos p).ne'

def change (T : κ → ℝ) (hT : ∀ y, 0 ≤ T y) (ht : ν.mean T = 1) : Weights κ where
  mass y := ν.mass y * T y
  nonneg y := mul_nonneg (ν.nonneg _) (hT y)
  total := ht

lemma escort_ratio (p : ℝ) (T : κ → ℝ) (hT : ∀ y, 0 ≤ T y) (ht : ν.mean T = 1) :
    (ν.change T hT ht).powerSum p / ν.powerSum p =
      (ν.escort p).mean (fun y => (T y)^p) := by
  rw [powerSum, sum_div, mean]
  apply sum_congr rfl
  intro y _
  simp only [change, escort, Real.mul_rpow (ν.nonneg y) (hT y), div_mul_eq_mul_div]

def rowSum (n : ℕ) (A : ι → ℝ) (H : ι → κ → ℝ) (u : ℝ) :=
  ∑ i, A i * (max (ν.mean (H i) - u) 0)^n

lemma direction_mean (f g : κ → ℝ) (t : ℝ) (hT : ∀ y, 0 ≤ 1 + t*f y)
    (ht : ν.mean (fun y => 1+t*f y) = 1) :
    (ν.change (fun y => 1+t*f y) hT ht).mean g =
      ν.mean g + t * ∑ y, ν.mass y * g y * f y := by
  unfold mean change
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  dsimp
  ring

/-- Changing ν alone in the objective gives the comparison hmax after
taking a positive power. Here u is the threshold plus the current shift,
and A absorbs the shift factor and the other colour. -/
theorem subset_bound_supported {n : ℕ} {r p u S : ℝ} (H : ι → κ → ℝ) (A : ι → ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hn : 1 ≤ (n:ℝ)*r) (hn' : 0 < n)
    (hs : 0 < S) (ha : ∀ i, 0 ≤ A i)
    (hmass : ∀ i, μ.mass i * S = A i * (max (ν.mean (H i) - u) 0)^n)
    (hmax : ∀ ν' : Weights κ, (∀ y, ν.mass y = 0 → ν'.mass y = 0) →
      (ν'.rowSum n A H u/S)^r ≤ (ν'.powerSum p/ν.powerSum p) ^ (1/(2*p))) :
    ν.Dominates (ν.escort p) := by
  let W := fun i y => ν.mass y * H i y / (ν.mean (H i) - u)
  apply μ.dominates_of_maximum ν (ν.escort p) (W := W) hp hr hn
  · intro y hy
    simp [escort, hy, zero_rpow hp.ne']
  intro f hf t hT
  have ht : ν.mean (fun y => 1 + t*f y) = 1 := by
    rw [mean_add, mean_scale, mean_const, hf, mul_zero, add_zero]
  let ν' := ν.change (fun y => 1+t*f y) hT ht
  have h := hmax ν' (by intro y hy; simp [ν',change,hy])
  rw [show ν'.powerSum p/ν.powerSum p = _ from ν.escort_ratio p _ hT ht] at h
  apply le_trans _ h
  apply Real.rpow_le_rpow _ _ hr
  · exact μ.mean_nonneg (fun i => pow_nonneg (le_max_right _ _) _)
  rw [le_div_iff₀ hs, mean, sum_mul, rowSum]
  apply sum_le_sum
  intro i _
  rw [mul_right_comm (μ.mass i), hmass, mul_assoc, ← mul_pow]
  rcases le_or_gt (ν.mean (H i) - u) 0 with hi | hi
  · rw [max_eq_right hi, zero_mul, zero_pow hn'.ne', mul_zero]
    exact mul_nonneg (ha i) (pow_nonneg (le_max_right _ _) n)
  rw [max_eq_left hi.le, mul_max_of_nonneg _ _ hi.le, mul_zero]
  have he : (ν.mean (H i) - u) * (1+t * ∑ y, W i y * f y) = ν'.mean (H i) - u := by
    unfold W ν'
    rw [ν.direction_mean f _ t hT ht]
    simp only [div_mul_eq_mul_div, ← sum_div]
    field_simp
    ring
  rw [he]

theorem subset_bound {n : ℕ} {r p u S : ℝ} (H : ι → κ → ℝ) (A : ι → ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hn : 1 ≤ (n:ℝ)*r) (hn' : 0 < n)
    (hs : 0 < S) (ha : ∀ i, 0 ≤ A i)
    (hmass : ∀ i, μ.mass i * S = A i * (max (ν.mean (H i) - u) 0)^n)
    (hmax : ∀ ν' : Weights κ,
      (ν'.rowSum n A H u/S)^r ≤ (ν'.powerSum p/ν.powerSum p) ^ (1/(2*p))) :
    ν.Dominates (ν.escort p) := by
  exact μ.subset_bound_supported ν H A hp hr hn hn' hs ha hmass (fun ν' _ => hmax ν')

end Overlaps.Weights
