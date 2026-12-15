import Subthree.LoebIndependence

/-! Characteristic function of a centred normal variable specified by its second moment. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

def Normal (ν : Measure Ω) (X : Ω → ℝ) :=
  ν.map X = gaussianReal 0 (∫ ω, X ω ^ 2 ∂ν).toNNReal

def NormalPair (ν : Measure Ω) (X Y : Ω → ℝ) :=
  ∀ a b : ℝ, Normal ν (fun ω => a * X ω + b * Y ω)

lemma Normal.char (h : Normal ν X) :
    charFun (ν.map X) 1 = (Real.exp (-(∫ ω, X ω ^ 2 ∂ν)/2) : ℂ) := by
  rw [h,charFun_gaussianReal,Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _),
    Complex.ofReal_exp]
  push_cast
  congr 1
  ring

lemma NormalPair.left (h : NormalPair ν X Y) (a : ℝ) : Normal ν (fun ω => a * X ω) := by
  simpa only [zero_mul,add_zero] using h a 0

lemma NormalPair.right (h : NormalPair ν X Y) (b : ℝ) : Normal ν (fun ω => b * Y ω) := by
  simpa only [zero_mul,zero_add] using h 0 b

lemma NormalPair.residual (h : NormalPair ν X Y) (d : ℝ) :
    NormalPair ν X (fun ω => Y ω - d * X ω) := by
  intro a b
  have he (ω) : a * X ω + b * (Y ω - d * X ω) = (a-b*d)*X ω + b*Y ω := by ring
  simp_rw [he]
  exact h _ _

end Subthree.Frob.Loeb
