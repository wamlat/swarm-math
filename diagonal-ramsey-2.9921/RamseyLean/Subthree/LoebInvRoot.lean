import Subthree.LoebLaplacePower

/-! The derivative of the reciprocal square root supplies exactly three copies of the Laplace transform. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

def invRoot (x : ℝ) := (√x)⁻¹

lemma invRoot_identity {x y : ℝ} (hx : 0 ≤ x) (he : x^2 * y = 1) :
    0 < y ∧ invRoot y = x := by
  have hy : 0 < y := by
    by_contra! hn
    have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hn
    linarith
  refine ⟨hy,?_⟩
  have hh := congrArg Real.sqrt he
  rw [sqrt_mul (sq_nonneg x),sqrt_sq hx,sqrt_one] at hh
  exact inv_eq_of_mul_eq_one_left hh

lemma invRoot_deriv {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) (hp : 0 < f x) :
    HasDerivAt (fun u => invRoot (f u)) (-a / 2 * invRoot (f x) ^ 3) x := by
  have hs := sqrt_pos_of_pos hp
  have he : -a/2 * invRoot (f x)^3 = -(a/(2*√(f x))) / (√(f x))^2 := by
    unfold invRoot
    field_simp
  rw [he]
  exact (h.sqrt hp.ne').inv hs.ne'

lemma laplace_nonneg (ν : Measure Ω) (H : J → Ω → ℝ) (t : J → ℝ) :
    0 ≤ laplaceSq ν H t := integral_nonneg fun _ => (exp_pos _).le

end Subthree.Frob.Loeb
