import Subthree.MinimumSignal

/-! It suffices to bound the sign changes of the third derivative
of the translated smoothed minimum. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


lemma Signal.h_int {s : ℝ} {A : ℝ → ℂ} (h : Signal s A) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    Integrable (fun u => A u * H (line s u) c) := by
  have he := h.cont.mul (cont_freq h.valid hc)
  apply ((h.moment 2).norm.div_const (1-base s)).mono' he.aestronglyMeasurable
  apply Eventually.of_forall
  intro u
  have hh := H_norm (strip h.valid u) hc
  rw [line_re] at hh
  change ‖A u * H (line s u) c‖ ≤ ‖A u * line s u ^ 2‖ / (1-base s)
  rw [norm_mul,norm_mul,norm_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg (A u))

variable {p : Form} {δ : ℝ} {a b : Action}

lemma fee_eq (h : Signal p.s (density p δ a b)) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    fee p δ a b c = withH p.s (density p δ a b) c := by
  have he : (∫ u, (density p δ a b u * H (line p.s u) c).re) =
      withH p.s (density p δ a b) c := integral_re (h.h_int hc)
  rw [← he,fee,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    simp only [insertH,density,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]

def Third (p : Form) (δ : ℝ) (a b : Action) (x : ℝ) :=
  (shifted p.s (density p δ a b) 3 x).re

def Ordered (p : Form) (r q : Range) : Prop :=
  ∀ n : ℕ, ∀ x ∈ allowed r (n+4), ∀ y ∈ allowed q (n+4),
    SignOrder (Third p (damping n) (act x) (act y)) Set.univ

theorem shape_of_order {r q : Range} (hr : r.C ≤ 1) (hq : q.C ≤ 1)
    (h : Ordered p r q) : Pattern p r q := by
  intro n x hx y hy
  have hd := damping_pos n
  have ha := control_act hx
  have hb := control_act hy
  have hs := signal p hr hq ha hb hd
  have ht := hs.behavior (density_ne p _ _ _ 0) (density_conj p x y _) (h n x hx y hy)
  apply Curve.of_average ht hs.growth hr (fee_cont p hr hq ha hb hd)
  · exact (fee_eq hs ⟨le_rfl,zero_le_one⟩).trans hs.at_zero
  intro c hc
  have he := limit_range hr (Ioo_subset_Icc_self hc)
  exact (fee_eq hs he).trans (hs.average ⟨hc.1,he.2⟩)

end Kernel

end Subthree.Marginal.Extreme
