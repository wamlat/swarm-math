import Subthree.LoebRegression

/-! A scalar characteristic-function test for independence of two real observables. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

theorem independent_test [IsProbabilityMeasure ν] (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ a b : ℝ, charFun (ν.map fun ω => a * X ω + b * Y ω) 1 =
      charFun (ν.map fun ω => a * X ω) 1 * charFun (ν.map fun ω => b * Y ω) 1) :
    IndepFun X Y ν := by
  apply (indepFun_iff_charFun_prod hx.aemeasurable hy.aemeasurable).mpr
  intro t
  have hm : Measurable (fun ω => WithLp.toLp 2 (X ω,Y ω)) :=
    (WithLp.measurable_toLp 2 _).comp (hx.prodMk hy)
  have he := h t.ofLp.1 t.ofLp.2
  have hs (a : ℝ) (Z : Ω → ℝ) (hz : Measurable Z) :
      charFun (ν.map fun ω => a * Z ω) 1 = charFun (ν.map Z) a := by
    have ht := charFun_map_mul (μ := ν.map Z) a 1
    rw [mul_one,Measure.map_map (by fun_prop) hz] at ht
    exact ht
  rw [hs _ _ hx,hs _ _ hy] at he
  refine Eq.trans ?_ he
  rw [charFun_apply,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [real_inner_comm,WithLp.prod_inner_apply]
  simp [mul_comm]

end Subthree.Frob.Loeb
