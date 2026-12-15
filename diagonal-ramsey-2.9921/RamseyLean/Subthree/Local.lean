import Subthree.Outside

/-! Measurability and integrability on bounded finite windows. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Filter

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {f g : M → ℝ}

structure Bdd (B : Window Ω M) (f : M → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ᵐ x ∂B.intensity, |f x| ≤ C

namespace Bdd

lemma const (B : Window Ω M) (c : ℝ) : Bdd B (fun _ => c) :=
  ⟨measurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

lemma add (h : Bdd B f) (k : Bdd B g) : Bdd B (fun x => f x+g x) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨h.meas.add k.meas,c+d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma sub (h : Bdd B f) (k : Bdd B g) : Bdd B (fun x => f x-g x) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨h.meas.sub k.meas,c+d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  simpa only [sub_eq_add_neg,abs_neg] using
    (abs_add_le (f x) (-g x)).trans (add_le_add hx (show |-g x| ≤ d by simpa using hy))

lemma mul (h : Bdd B f) (k : Bdd B g) : Bdd B (fun x => f x*g x) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨h.meas.mul k.meas,c*d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma scale (h : Bdd B f) (c : ℝ) : Bdd B (fun x => c*f x) := (const B c).mul h
lemma div (h : Bdd B f) (c : ℝ) : Bdd B (fun x => f x/c) := by
  simpa only [div_eq_mul_inv] using h.mul (const B c⁻¹)

lemma ex (h : Bdd B f) : Bdd B (fun x => exp (f x)) := by
  obtain ⟨c,hc⟩ := h.bound
  refine ⟨h.meas.exp,exp c,?_⟩
  filter_upwards [hc] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans hx)

lemma choose {S : Set M} (hs : MeasurableSet S) (h : Bdd B f) (k : Bdd B g)
    [DecidablePred (· ∈ S)] : Bdd B (fun x => if x ∈ S then f x else g x) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨Measurable.ite hs h.meas k.meas,max c d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  split
  · exact le_max_of_le_left hx
  · exact le_max_of_le_right hy

lemma high (h : Bdd B f) (k : Bdd B g) : Bdd B (fun x => max (f x) (g x)) := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,hd⟩ := k.bound
  refine ⟨h.meas.max k.meas,max c d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  rcases le_total (f x) (g x) with e|e
  · rw [max_eq_right e]; exact le_max_of_le_right hy
  · rw [max_eq_left e]; exact le_max_of_le_left hx

lemma normed (h : Bdd B f) : Bdd B (norm f) := h.ex.sub (const _ 1)
lemma weight (h : Bdd B f) : Bdd B (mass f) := h.normed.sub h

lemma int [IsFiniteMeasure B.intensity] (h : Bdd B f) : Integrable f B.intensity := by
  obtain ⟨c,hc⟩ := h.bound
  apply (integrable_const c).mono' h.meas.aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using hc

end Bdd

structure Local (B : Window Ω M) (a : Model Ω M) : Prop where
  finite : IsFiniteMeasure B.intensity
  pos : ∀ j x, 0 ≤ a.jump j x
  bdd : ∀ j, Bdd B (a.jump j)

lemma Local.linear (h : Local B a) (j : Bool) (t : ℝ) : Bdd B (a.B j t) :=
  (h.bdd j).add ((h.bdd (!j)).scale t)

lemma Local.nn (h : Local B a) (j : Bool) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    0 ≤ a.B j t x := add_nonneg (h.pos _ x) (mul_nonneg ht (h.pos _ x))

def φ (x : ℝ) := exp x - 1 - x
lemma φ_nn (x : ℝ) : 0 ≤ φ x := by unfold φ; linarith [add_one_le_exp x]
lemma φ_inc {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : φ x ≤ φ y := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at hh
  unfold φ
  nlinarith [one_le_exp_iff.mpr hx]

lemma moment_nn (B : Window Ω M) (D : M → ℝ) : 0 ≤ moment B D :=
  integral_nonneg fun x => φ_nn (D x)

end Subthree.Poisson
