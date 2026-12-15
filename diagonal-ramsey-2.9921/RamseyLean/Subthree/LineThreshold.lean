import Subthree.LineCharge

/-! Multiplying the line estimate by n times the next frequency threshold gives a vanishing bound. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {w : (Fin (d+1) → L) → ℝ}

def barrier (n d : ℕ) := Rates.ell n ^ (2*(d-1)) / (n:ℝ)^d

def lineCost (k d : ℕ) (C : ℝ) (n : ℕ) := (2*(k:ℝ)^d / speed C) / Rates.ell n

lemma barrier_pos (hn : 0 < n) (d : ℕ) : 0 < barrier n d :=
  div_pos (pow_pos (Rates.ell_pos _) _) (by positivity)

lemma lineCost_limit (k d : ℕ) (C : ℝ) : Tendsto (lineCost k d C) atTop (𝓝 0) :=
  Rates.ell_limit.const_div_atTop _

theorem Lines.weighted (h : Lines w) (hf : Family μ u n k C) (hd : 2 ≤ d)
    (ht : 2*widthAt n k d^d ≤ n) :
    n * barrier n (d+1) * (∑ b, frequency μ u b * w b) ≤ lineCost k d C n := by
  have hc := speed_pos hf.constant
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr hf.power
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr hf.width
  have he := Rates.ell_pos n
  have hw := zero_lt_one.trans_le (width_one n k d)
  have hl := h.charge hf hd ht
  unfold capacity at hl
  rw [Nat.cast_mul,mul_pow,pow_succ (Rates.ell n)] at hl
  unfold barrier lineCost
  rw [Nat.add_sub_cancel,pow_succ (n:ℝ)]
  field_simp at hl ⊢
  linarith only [hl]

end Subthree.Labels
