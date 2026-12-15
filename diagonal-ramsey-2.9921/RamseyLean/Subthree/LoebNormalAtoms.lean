import Subthree.LoebFiniteAtoms

/-! Adding an independent Gaussian term changes only the Gaussian variance in the finite spectral law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable [Fintype J] [IsProbabilityMeasure ν]

def FiniteAtoms.add_normal (D : FiniteAtoms ν Y J) (h : Normal ν X)
    (hm : Measurable X) (hl : MemLp X 2 ν) (hi : IndepFun X Y ν) :
    FiniteAtoms ν (X + Y) J where
  g := (∫ ω, X ω ^ 2 ∂ν) + D.g
  c := D.c
  hg := add_nonneg (integral_nonneg fun _ => sq_nonneg _) D.hg
  hc := D.hc
  meas := hm.add D.meas
  lp := hl.add D.lp
  zero := by
    simp only [Pi.add_apply]
    rw [integral_add (hl.integrable (by norm_num)) (D.lp.integrable (by norm_num)),
      h.mean hm,D.zero,add_zero]
  variance := by
    have ho := hi.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable
      D.meas.aestronglyMeasurable
    rw [D.zero,mul_zero] at ho
    simp only [Pi.add_apply]
    rw [variance_add hl D.lp ho,D.variance,add_assoc]
  transform t ht := by
    have hy := D.meas
    rw [hi.mgf_add (by fun_prop) (by fun_prop),D.transform t ht,h.mgf_formula hm,
      ← Real.exp_add]
    congr 1
    ring

theorem shifted_squares (h : Normal ν X) (hm : Measurable X)
    (hl : MemLp X 2 ν) (hg : Family ν H) (hi : IndepFun X (centeredSquares ν H) ν) :
    Nonempty (FiniteAtoms ν (X + centeredSquares ν H) J) :=
  hg.finite_atoms.map fun D => D.add_normal h hm hl hi

end Subthree.Frob.Loeb
