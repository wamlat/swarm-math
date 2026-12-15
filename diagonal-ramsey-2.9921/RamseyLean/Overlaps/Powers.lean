module

public import Overlaps.Pointwise

/-! Odd powers and the two versions of the scalar estimate. -/

@[expose] public section
noncomputable section
open Real
namespace Overlaps
open Param

def L (m : ℕ) := 2*m + 1

lemma L_pos (m : ℕ) : 0 < (L m : ℝ) := by unfold L; positivity
lemma L_odd (m : ℕ) : Odd (L m) := ⟨m, rfl⟩

/-- Truncate the base before taking the odd power. -/
def D (m : ℕ) (x : ℝ) := (max (1 + x/(L m:ℝ)) 0) ^ L m

def P (m : ℕ) (x y : ℝ) := (1 + 2*s*(x+y)/(L m:ℝ)) ^ m

def J (m : ℕ) (x y : ℝ) := 1 + x^6 + y^6 + (P m x y)^2

lemma D_nonneg (m : ℕ) (x : ℝ) : 0 ≤ D m x := pow_nonneg (le_max_right _ _) _

lemma D_mono (m : ℕ) : Monotone (D m) := fun _ _ h =>
  (L_odd m).pow_le_pow.mpr (max_le_max (by gcongr) le_rfl)

lemma D_le_exp (m : ℕ) (x : ℝ) : D m x ≤ exp x := by
  have e : exp x = exp (x/(L m:ℝ)) ^ L m := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (L_pos m).ne']
  rw [e]
  apply (L_odd m).pow_le_pow.mpr
  exact max_le (by simpa [add_comm] using add_one_le_exp (x/(L m:ℝ))) (exp_pos _).le

/-- The two alternatives have the same proof once the pointwise estimate
and the permitted range of the second overlap are specified. -/
structure Profile where
  tilt : ℝ
  height : ℝ
  coeff : ℝ
  tilt_pos : 0 < tilt
  height_pos : 0 < height
  coeff_nonneg : 0 ≤ coeff
  second : Set ℝ
  closed : IsClosed second
  contact : ∀ x y : ℝ, y ∈ second →
    1 + (x+y+coeff*x*y*exp (s*(x+y)))/height ≤
      min (exp (psi height+x+tilt*y)) (exp (psi (tilt*height)+tilt*x+y))

def two : Profile where
  tilt := t
  height := h
  coeff := c
  tilt_pos := t_pos
  height_pos := h_pos
  coeff_nonneg := c_pos.le
  second := Set.univ
  closed := isClosed_univ
  contact := fun x y _ => two_overlap_pointwise x y

def single (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : Profile where
  tilt := v
  height := u
  coeff := 0
  tilt_pos := hv
  height_pos := hu
  coeff_nonneg := le_rfl
  second := {0}
  closed := isClosed_singleton
  contact := by
    intro x y hy
    have : y = 0 := hy
    simpa [this] using one_overlap_pointwise hu hv x

namespace Profile
variable (q : Profile)

def U (m : ℕ) (x y : ℝ) := 1 + (x+y+q.coeff*x*y*P m x y)/q.height

def red (m : ℕ) (x y : ℝ) := exp (psi q.height) * D m x * D m (q.tilt*y)

def blue (m : ℕ) (x y : ℝ) := exp (psi (q.tilt*q.height)) * D m (q.tilt*x) * D m y

def gain (m : ℕ) (x y : ℝ) := min (q.red m x y) (q.blue m x y)

lemma gain_nonneg (m : ℕ) (x y : ℝ) : 0 ≤ q.gain m x y :=
  le_min (mul_nonneg (mul_nonneg (exp_pos _).le (D_nonneg _ _)) (D_nonneg _ _))
    (mul_nonneg (mul_nonneg (exp_pos _).le (D_nonneg _ _)) (D_nonneg _ _))

lemma gain_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (m : ℕ) :
    q.gain m x y ≤ exp (psi q.height + M + q.tilt*M) := by
  apply (min_le_left _ _).trans
  rw [exp_add, exp_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((D_le_exp m x).trans (exp_le_exp.mpr (le_trans (le_abs_self x) hx))) (exp_pos _).le)
    ((D_le_exp m _).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self y) hy) q.tilt_pos.le)))
    (D_nonneg _ _) (by positivity)

end Profile
end Overlaps
