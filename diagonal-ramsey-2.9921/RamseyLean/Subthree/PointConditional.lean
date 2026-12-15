import Subthree.PointSubsequence

/-! Measurability of the compensated sum and its conditional squared error as the type pair varies. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}
open ProbabilityTheory
variable {ρ : Measure Ξ} {K : Kernel Ξ Ω} [IsMarkovKernel K]
  {Y : Ω → ℝ} {b : Bool → Space → ℝ} {Z : Bool → Ω → ℝ}

omit [IsMarkovKernel K] in
lemma Paths.center_meas (D : Paths Ω) (K : Kernel Ξ Ω) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) :
    Measurable (fun z : Ξ × Ω => D.center (K z.1) r S f z.2) := by
  let J : Kernel Ξ Space := ⟨fun x => D.intensity (K x),D.intensity_meas.comp K.measurable⟩
  have hm := (visible_meas r).inter hs
  have hi := hf.stronglyMeasurable.integral_kernel (κ := J.restrict hm)
  simp only [Kernel.restrict_apply] at hi
  exact ((D.total_meas r hs hf).comp measurable_snd).sub (hi.measurable.comp measurable_fst)

def Paths.sqError (D : Paths Ω) (K : Kernel Ξ Ω) (n : ℕ) (C : Cover)
    (f : Space → ℝ) (Y : Ω → ℝ) (x : Ξ) :=
  second (K x) (D.center (K x) n (C.keep n) f - Y)

lemma Paths.sqError_meas (D : Paths Ω) (K : Kernel Ξ Ω) [IsMarkovKernel K] (n : ℕ) (C : Cover)
    (hf : Measurable f) (hy : Measurable Y) : Measurable (D.sqError K n C f Y) := by
  have hh := D.center_meas K n (C.measurable n) hf
  have ht := (hh.sub (hy.comp measurable_snd)).pow_const 2
  exact (ht.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

end Subthree.Frob.Prefix
