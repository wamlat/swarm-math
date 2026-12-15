import Subthree.LoebSlabBounds

/-! The ceiling in the degree of the approximation costs at most a factor two at nonnegative thresholds. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}

def degreeAt (a : ℝ) (n : ℕ) := ⌈exp ((n:ℝ)^2 * a + n)⌉₊

lemma degree_lower (n : ℕ) (h : x ≤ a) :
    exp n ≤ (degreeAt a n:ℝ) * exp (-((n:ℝ)^2*x)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))]

lemma degree_upper (ha : 0 ≤ a) (h : a < x) :
    ∀ᶠ n : ℕ in atTop, (degreeAt a n:ℝ) * exp (-((n:ℝ)^2*x)) ≤ 2 * exp (-(n:ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)).eventually
    (eventually_ge_atTop 2)] with n hn
  have hl : 1 ≤ exp ((n:ℝ)^2 * a + n) := one_le_exp_iff.mpr (by positivity)
  have hm : (degreeAt a n:ℝ) ≤ 2 * exp ((n:ℝ)^2 * a + n) := by
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]

def cutoff (a : ℝ) (n : ℕ) :=
  if 0 ≤ a then slabTest ((n:ℝ)^2) (sq_nonneg _) (degreeAt a n)
  else (ExpSum.single 0 le_rfl).compl

theorem cutoff_good (a : ℝ) (n : ℕ) : (cutoff a n).Good := by
  unfold cutoff
  split
  · exact slab_good _ _
  intro x _
  simp [ExpSum.compl_eval,ExpSum.compl_weight,ExpSum.single_eval,ExpSum.single_weight]

end Subthree.Frob.Loeb
