module

public import Overlaps.Gain

/-! Passage from odd exponents to all sufficiently large integers. -/

@[expose] public section
noncomputable section
namespace Overlaps

/-- Truncated power at the actual exponent n. Thus D m = truncPower (2*m+1). -/
def truncPower (n : ℕ) (x : ℝ) : ℝ := (max (1 + x/(n:ℝ)) 0)^n

lemma truncPower_nonneg (n : ℕ) (x : ℝ) : 0 ≤ truncPower n x :=
  pow_nonneg (le_max_right _ _) _

/-- Bernoulli applied to the ratio of two successive bases. -/
lemma truncPower_step {n : ℕ} (hn : 0 < n) (x : ℝ) :
    truncPower n x ≤ truncPower (n+1) x := by
  let a := 1+x/(n:ℝ)
  let b := 1+x/((n:ℝ)+1)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases le_or_gt a 0 with ha | ha
  · have h : truncPower n x = 0 := by
      unfold truncPower
      rw [max_eq_right ha, zero_pow hn.ne']
    rw [h]
    exact truncPower_nonneg _ _
  have hb : 0 < b := by
    unfold a at ha
    unfold b
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ (by positivity)]
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hn'] at ha
    linarith
  have h : 1/a ≤ (b/a)^(n+1) := by
    have he : 1 + ((n:ℝ)+1) * (b/a-1) = 1/a := by
      rw [eq_div_iff ha.ne', add_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ ha.ne']
      unfold a b
      field_simp
      ring
    have ht := one_add_mul_le_pow (show -2 ≤ b/a-1 by linarith [div_pos hb ha]) (n+1)
    rw [Nat.cast_add, Nat.cast_one, he, add_sub_cancel] at ht
    exact ht
  rw [div_pow, le_div_iff₀ (by positivity), pow_succ a,
    ← mul_assoc, div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ ha.ne'] at h
  unfold truncPower
  rw [Nat.cast_add, Nat.cast_one, max_eq_left ha.le, max_eq_left hb.le]
  exact h

lemma truncPower_mono {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) (x : ℝ) :
    truncPower n x ≤ truncPower k x := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (truncPower_step (lt_of_lt_of_le hn hk) x)

namespace Profile
variable (q : Profile)

def minGain (n : ℕ) (x y : ℝ) :=
  min (Real.exp (psi q.height) * truncPower n x * truncPower n (q.tilt*y))
    (Real.exp (psi (q.tilt*q.height)) * truncPower n (q.tilt*x) * truncPower n y)

lemma gain_le_minGain {m n : ℕ} (hn : L m ≤ n) (x y : ℝ) :
    q.gain m x y ≤ q.minGain n x y := by
  have hp : 0 < L m := by unfold L; omega
  have hprod : ∀ a u v : ℝ, Real.exp a * D m u * D m v ≤
      Real.exp a * truncPower n u * truncPower n v := by
    intro a u v
    exact mul_le_mul (mul_le_mul_of_nonneg_left (truncPower_mono hp hn u) (Real.exp_pos _).le)
      (truncPower_mono hp hn v) (D_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (truncPower_nonneg _ _))
  exact min_le_min (hprod _ _ _) (hprod _ _ _)

end Profile

/-- The averaging lemma of the revised manuscript, for arbitrary large
integer exponents and with no dimension bound. -/
theorem overlap_gain (q : Profile) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ n ≥ N, ∀ {ι : Type*} [Fintype ι] (μ : Weights ι)
      (X Y d e : ι → ι → ℝ) (E : ι → ι → Prop) [DecidableRel E],
      Gram X → Gram Y → (∀ i j, Y i j ∈ q.second) →
      (∀ i j, |d i j-1| ≤ κ) → (∀ i j, |e i j-1| ≤ κ) →
      μ.avg (fun i j => truncPower n (d i j*X i j) + truncPower n (e i j*Y i j)) ≤ C →
      μ.avg (fun i j => if E i j then 0 else 1) ≤ κ →
      1 - ε ≤ μ.avg (fun i j => if E i j then
        q.minGain n (d i j*X i j) (e i j*Y i j) else 0) := by
  obtain ⟨m, κ, hk, H⟩ := perturbed_gain q hC hε
  refine ⟨L m, κ, hk, ?_⟩
  intro n hn ι inst μ X Y d e E dec hx hy hy' hd he hc hb
  have hp : 0 < L m := by unfold L; omega
  have h := (μ.avg_mono fun i j => add_le_add
    (truncPower_mono hp hn (d i j*X i j)) (truncPower_mono hp hn (e i j*Y i j))).trans hc
  apply (H m le_rfl μ X Y d e E hx hy hy' hd he h hb).trans
  apply μ.avg_mono
  intro i j
  split
  · exact q.gain_le_minGain hn _ _
  · exact le_rfl

end Overlaps
