import Subthree.LoebRegressionSlope

/-! Nonnegative cross moment of the centred Gaussian pair implies association of its law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

theorem NormalPair.associated [IsProbabilityMeasure ν] (h : NormalPair ν X Y)
    (mx : Measurable X) (my : Measurable Y) (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hn : 0 ≤ ∫ ω, X ω * Y ω ∂ν) :
    Compare.Associated (ν.map fun ω => (X ω,Y ω)) := by
  obtain ⟨d,hd,hz⟩ := slope_orthogonal hx hy hn
  have mv : Measurable (fun ω => Y ω - d * X ω) :=
    my.sub (measurable_const.mul mx)
  have hi := (h.residual d).independent mx mv hx (hy.sub (hx.const_mul d)) hz
  exact associated_regression mx my hd hi

end Subthree.Frob.Loeb
