import Subthree.TwoColours

/-! Integrate the pointwise segment. Its endpoints and scale do
not depend on the intensity measure. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Compare
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {b : Budget}


lemma Region.credit_nn {t ρ : ℝ} {c : Coeff t} {D : M → ℝ} {S : Set M} {j : Bool}
    (h : Region B a j c D S ρ) (i : M) : 0 ≤ h.credit i := by
  unfold credit
  split
  · exact c.positive (h.localData.pos _ _) (h.localData.pos _ _) (h.small i ‹_›)
  · exact tail_bound c (h.localData.pos _ _) (h.localData.pos _ _) (h.large i ‹_›)

namespace Two
variable (e : Two a b) (l : Local B a)

lemma segment (i : M) :
    (e.redRegion l).credit i/(1+b.p)+(e.blueRegion l).credit i/(1+b.q) ≤ mass e.D i := by
  have hx := l.pos true i
  have hy := l.pos false i
  change _ ≤ φ (e.D i)
  by_cases hi : i ∈ e.S
  · have he : e.D i = big a b i := by rw [D,ite_eq_left hi]
    simp only [Region.credit,hi,↓reduceIte,Bool.not_true,Bool.not_false]
    rcases le_total (a.B true b.t i) (a.B false b.s i) with h|h
    · exact e.left.small e.right e.hh e.lr hx hy (he.trans (max_eq_right h))
        ((e.redRegion l).small i hi) (e.smallHeight l hi)
    · rw [add_comm]
      exact e.right.small e.left e.hh e.rl hy hx (he.trans (max_eq_left h))
        ((e.blueRegion l).small i hi) (e.smallHeight l hi)
  · have he : e.D i = e.low i := by rw [D,ite_eq_right hi]
    simp only [Region.credit,hi,↓reduceIte,Bool.not_true,Bool.not_false]
    rcases le_total (a.B true e.c.q i) (a.B false e.d.q i) with h|h
    · exact e.left.corner e.d hx (e.off hi) (he.trans (max_eq_right h))
    · rw [add_comm]
      exact e.right.corner e.c hy (e.off hi) (he.trans (max_eq_left h))

lemma amounts :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ moment B e.D ∧
      (e.redRegion l).amount-moment B e.D ≤ u*b.p-(moment B e.D-u) ∧
      (e.blueRegion l).amount-moment B e.D ≤ (moment B e.D-u)*b.q-u := by
  let _ := l.finite
  have ir := ((e.redRegion l).integrable e.red).div_const (1+b.p)
  have ib := ((e.blueRegion l).integrable e.blue).div_const (1+b.q)
  have hsum := integral_mono (ir.add ib) (e.bounded l).weight.int (e.segment l)
  rw [integral_add' ir ib,integral_div,integral_div] at hsum
  let u := (e.redRegion l).amount/(1+b.p)
  have hu : 0 ≤ u := div_nonneg (integral_nonneg (e.redRegion l).credit_nn) e.left.den.le
  have hv : (e.blueRegion l).amount/(1+b.q) ≤ moment B e.D-u :=
    le_sub_iff_add_le'.mpr hsum
  have h₁ : 0 ≤ (e.blueRegion l).amount := integral_nonneg (e.blueRegion l).credit_nn
  have h₂ := (div_le_iff₀ e.right.den).mp hv
  have h₃ : u*(1+b.p) = (e.redRegion l).amount := div_mul_cancel₀ _ e.left.den.ne'
  exact ⟨u,hu,sub_nonneg.mp ((div_nonneg h₁ e.right.den.le).trans hv),
    by linarith only [h₃],by linarith only [h₂]⟩

include l in
lemma mass_bound :
    moment B e.D ≤ moment B (a.B true b.t)+moment B (a.B false b.s) := by
  let _ := l.finite
  unfold moment
  rw [← integral_add (l.linear _ _).weight.int (l.linear _ _).weight.int]
  apply integral_mono (e.bounded l).weight.int
    ((l.linear _ _).weight.int.add (l.linear _ _).weight.int)
  intro i
  apply (φ_inc (e.nn l i) (e.chain l i).2).trans
  unfold big
  rcases le_total (a.B true b.t i) (a.B false b.s i) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (φ_nn _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (φ_nn _)

end Two
end Subthree.Poisson
