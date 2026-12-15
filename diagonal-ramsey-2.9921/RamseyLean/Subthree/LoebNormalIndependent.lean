import Subthree.LoebNormalChar

/-! Two jointly Gaussian real observables with zero cross moment are independent. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

lemma orthogonal_sum (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hz : (∫ ω, X ω * Y ω ∂ν) = 0) (a b : ℝ) :
    (∫ ω, (a * X ω + b * Y ω)^2 ∂ν) =
      (∫ ω, (a * X ω)^2 ∂ν) + (∫ ω, (b * Y ω)^2 ∂ν) := by
  have he (ω) : (a * X ω + b * Y ω)^2 =
      (a * X ω)^2 + (b * Y ω)^2 + 2*a*b * (X ω*Y ω) := by ring
  have hf := (hx.const_mul a).integrable_sq
  have hg := (hy.const_mul b).integrable_sq
  have ht : Integrable (fun ω => X ω * Y ω) ν := hx.integrable_mul hy
  simp_rw [he]
  rw [integral_add (show Integrable (fun ω => (a*X ω)^2 + (b*Y ω)^2) ν from hf.add hg) (ht.const_mul _),integral_add hf hg,integral_const_mul,hz,
    mul_zero,add_zero]

theorem NormalPair.independent [IsProbabilityMeasure ν] (h : NormalPair ν X Y)
    (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hz : (∫ ω, X ω * Y ω ∂ν) = 0) : IndepFun X Y ν := by
  apply independent_test mx my
  intro a b
  rw [(h a b).char,(h.left a).char,(h.right b).char,orthogonal_sum hx hy hz,
    ← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

end Subthree.Frob.Loeb
