module

public import Overlaps.Limits

/-! Pointwise control of the tails by a quantity with bounded mean. -/

@[expose] public section
noncomputable section
open Real
namespace Overlaps

lemma one_le_J (m : ℕ) (x y : ℝ) : 1 ≤ J m x y := by
  unfold J
  linarith only [show 0 ≤ x^6 by positivity, show 0 ≤ y^6 by positivity, sq_nonneg (P m x y)]

def radius (x y : ℝ) := max 1 (max |x| |y|)

lemma radius_six (x y : ℝ) : (radius x y)^6 ≤ 1 + x^6 + y^6 := by
  have hx : 0 ≤ x^6 := by positivity
  have hy : 0 ≤ y^6 := by positivity
  unfold radius
  rcases max_choice (1:ℝ) (max |x| |y|) with h | h <;> rw [h]
  · linarith only [hx,hy]
  rcases max_choice |x| |y| with e | e <;> rw [e, (show Even 6 from ⟨3, rfl⟩).pow_abs]
  · linarith only [hy]
  · linarith only [hx]

namespace Profile
variable (q : Profile)

def factor := 1 + (2+q.coeff)/q.height

/-- Multiplying the comparison polynomial by the box radius still leaves
a bound in terms of just the sixth moments and the square of P. -/
lemma radius_U (m : ℕ) (x y : ℝ) :
    radius x y * q.U m x y ≤ q.factor * J m x y := by
  let R := radius x y
  let p := P m x y
  have hR : 1 ≤ R := le_max_left _ _
  have h0 : 0 ≤ R := by linarith
  have hx : |x| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy : |y| ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have h6 : R^6 + p^2 ≤ J m x y := add_le_add_left (radius_six x y) _
  have h1 : R ≤ J m x y := by
    have h := pow_le_pow_right₀ hR (show 1 ≤ (6:ℕ) by decide)
    rw [pow_one] at h
    linarith only [h,h6,sq_nonneg p]
  have h2 : R^2 ≤ J m x y := by
    linarith only [pow_le_pow_right₀ hR (show 2 ≤ (6:ℕ) by decide),h6,sq_nonneg p]
  have h3 : R^3*|p| ≤ J m x y := by
    have h := sq_nonneg (R^3 - |p|)
    rw [sub_sq, sq_abs] at h
    linarith only [h,h6,one_le_J m x y]
  have hxy : R*(x+y) ≤ 2*J m x y := by
    have u : x+y ≤ R+R := add_le_add (le_trans (le_abs_self _) hx) (le_trans (le_abs_self _) hy)
    linarith only [mul_le_mul_of_nonneg_left u h0, h2]
  have hprod : R*(x*y*p) ≤ J m x y := by
    apply le_trans _ h3
    calc
      _ ≤ R*|x*y*p| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ = R*(|x| * |y| * |p|) := by rw [abs_mul, abs_mul]
      _ ≤ R*(R*R*|p|) := by gcongr
      _ = R^3*|p| := by ring
  have ha : R*(x+y+q.coeff*x*y*p) ≤ (2+q.coeff)*J m x y := by
    linarith only [hxy, mul_le_mul_of_nonneg_left hprod q.coeff_nonneg]
  change R*(1+(x+y+q.coeff*x*y*p)/q.height) ≤ (1+(2+q.coeff)/q.height)*J m x y
  rw [mul_add, mul_one, ← mul_div_assoc, add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add h1 (div_le_div_of_nonneg_right ha q.height_pos.le)

lemma outside {r : ℝ} (hr : 0 < r) (m : ℕ) {x y : ℝ}
    (hxy : q.factor/r < radius x y) : q.U m x y ≤ r * J m x y := by
  have hp : 0 < radius x y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply le_of_mul_le_mul_left _ hp
  apply (q.radius_U m x y).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hxy).le
    (le_trans zero_le_one (one_le_J m x y))

/-- On discarded pairs charge a fixed constant B. The error r J covers
all large entries, even for excluded pairs. -/
lemma uniform_error {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧ ∀ m ≥ N, ∀ x y d e : ℝ, y ∈ q.second →
      |d-1| ≤ κ → |e-1| ≤ κ → ∀ (E : Prop) [Decidable E],
      q.U m x y ≤ ((if E then q.gain m (d*x) (e*y) else 0) +
        B * (if E then 0 else 1)) + r*J m x y := by
  let M := q.factor/r
  let B := exp (psi q.height + M + q.tilt*M)
  obtain ⟨N, κ, hk, H⟩ := q.on_box M hr
  have hb : 0 < B := exp_pos _
  refine ⟨N, κ, B, hk, hb, ?_⟩
  intro m hm x y d e hy hd he E inst
  rcases le_or_gt (radius x y) M with h | h
  · have hx' := le_trans (show |x| ≤ radius x y from
      le_trans (le_max_left _ _) (le_max_right _ _)) h
    have hy' := le_trans (show |y| ≤ radius x y from
      le_trans (le_max_right _ _) (le_max_right _ _)) h
    have hJ := le_mul_of_one_le_right hr.le (one_le_J m x y)
    by_cases hE : E
    · simp only [hE, ↓reduceIte, mul_zero, add_zero]
      exact (H m hm x y d e hy hx' hy' hd he).trans (add_le_add_right hJ _)
    · simp only [hE, ↓reduceIte, mul_one, zero_add]
      have ha : |(1:ℝ)-1| ≤ κ := by simpa using hk.le
      have hu := H m hm x y 1 1 hy hx' hy' ha ha
      rw [one_mul, one_mul] at hu
      exact hu.trans (add_le_add (q.gain_le hx' hy' m) hJ)
  · apply (q.outside hr m h).trans
    apply le_add_of_nonneg_left
    split
    · simpa using q.gain_nonneg m (d*x) (e*y)
    · simpa using hb.le

end Profile
end Overlaps
