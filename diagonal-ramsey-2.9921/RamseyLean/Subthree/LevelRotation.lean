import Subthree.AngularTests

/-! Derive the mixed moment and repeated-coordinate identities
from the two-coordinate split. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}
namespace Level
open Rescale.Cut
variable (L : Level w) {s : Finset (Fin m)} {i : Fin m} {y : ℝ}

lemma two_part {i j : Fin m} (Y : Fin m → ℝ) :
    Surface.part w i {j} (w j) Y = w i * Y i + w j * Y j := by
  rw [Surface.part,quadratic,Rotating.dot,Finset.sum_singleton]

lemma mixed (h : L.Balanced) (i j : Fin m) (hne : w i ≠ w j) :
    (∫ Y, Y i * Y j ∂L.law) = L.tau := by
  have hi : i ∉ ({j} : Finset (Fin m)) := by simpa using (fun he => hne (congrArg w he) : i ≠ j)
  have hw : ∀ l ∈ ({j} : Finset (Fin m)), w l = w j := by simp
  let c := rate (w i) (w j)
  let f := fun Y : Fin m → ℝ => (w j * Y j - w i * Y i) + (w i-w j)*(Y i*Y j)
  have hz : (∫ Y, f Y ∂L.law) = 0 := by
    refine L.vanish (k := 0) hi hw (L.pos j) (by simp) (by unfold f; fun_prop)
      (Tilt.Angular.polynomial c) (by unfold Tilt.Angular.polynomial; fun_prop)
      (Tilt.Angular.two_test c) ?_
    intro Y t b ht hb
    have hi' := L.pos i
    have hj' := L.pos j
    rw [two_part] at ht
    unfold Tilt.Angular.polynomial c f
    rw [show t*(1-2*b) = t-2*(t*b) by ring,hb,ht,rate]
    field_simp
    ring
  have hi' : Integrable (fun Y => w j * Y j - w i * Y i) L.law :=
    ((L.finite j).const_mul _).sub ((L.finite i).const_mul _)
  unfold f at hz
  rw [integral_add hi' ((L.finite_mul i j).const_mul _),
    integral_sub ((L.finite j).const_mul _) ((L.finite i).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,h i,h j] at hz
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linarith only [hz]

lemma repeated (i j : Fin m) (hne : i ≠ j) (he : w i = w j) :
    (∫ Y, Y i * Y i ∂L.law) = 3 * ∫ Y, Y i * Y j ∂L.law := by
  have hi : i ∉ ({j} : Finset (Fin m)) := by simpa using hne
  have hw : ∀ l ∈ ({j} : Finset (Fin m)), w l = w j := by simp
  let f := fun Y : Fin m → ℝ => (w i)^2 * (Y i*Y i - 3*(Y i*Y j))
  have hz : (∫ Y, f Y ∂L.law) = 0 := by
    refine L.vanish (k := 0) hi hw (L.pos j) (by simp) (by unfold f; fun_prop)
      (fun t b => (t*b)^2 - 3*(t*b)*(t-t*b)) (by fun_prop) ?_ ?_
    · intro t
      simpa [rate,he] using Tilt.Angular.equal_test t
    intro Y t b ht hb
    rw [two_part] at ht
    unfold f
    rw [hb,ht,he]
    ring
  unfold f at hz
  rw [integral_const_mul,integral_sub (L.finite_mul i i)
    ((L.finite_mul i j).const_mul _),integral_const_mul] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sq_pos_of_pos (L.pos _)).ne')

theorem critical (h : L.Balanced) (hm : Negative (L.surface h).D) :
    (L.surface h).Conditions where
  maximum := hm
  mixed := L.mixed h
  repeated := L.repeated

end Level
end Subthree.Regular
