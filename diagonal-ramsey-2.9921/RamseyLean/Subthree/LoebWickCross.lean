import Subthree.LoebWickPolarization

/-! The conditional covariance of a centred Gaussian square with another square is twice the squared cross moment. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}

theorem NormalPair.wick (h : NormalPair ν X Y) (mx : Measurable X) (my : Measurable Y)
    (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) :
    (∫ ω, (X ω ^ 2 - second ν X) * Y ω ^ 2 ∂ν) = 2 * (∫ ω, X ω * Y ω ∂ν)^2 := by
  have nx : Normal ν X := by simpa using h.left 1
  have ny : Normal ν Y := by simpa using h.right 1
  have np : Normal ν (X+Y) := by simpa only [one_mul,Pi.add_def] using h 1 1
  have nn : Normal ν (X-Y) := by
    simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,Pi.sub_def] using h 1 (-1)
  have xp := nx.sq_lp mx hx
  have yp := ny.sq_lp my hy
  have hh := fourth_pm xp yp (np.sq_lp (mx.add my) (hx.add hy))
    (nn.sq_lp (mx.sub my) (hx.sub hy))
  obtain ⟨hp,hn⟩ := second_pm hx hy
  rw [nx.fourth mx hx,ny.fourth my hy,np.fourth (mx.add my) (hx.add hy),
    nn.fourth (mx.sub my) (hx.sub hy),hp,hn] at hh
  simp_rw [sub_mul]
  rw [integral_sub (f := fun ω => X ω ^ 2 * Y ω ^ 2) (xp.integrable_mul yp)
    (hy.integrable_sq.const_mul _),integral_const_mul]
  unfold second at *
  linear_combination -hh/12

end Subthree.Frob.Loeb
