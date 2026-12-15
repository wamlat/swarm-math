import Subthree.LoebCenteredRotation

/-! The finite-dimensional spectral formulas for a scalar score, including its Gaussian variance. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable [Fintype J] [IsProbabilityMeasure ν]

structure FiniteAtoms (ν : Measure Ω) (X : Ω → ℝ) (J : Type) [Fintype J] where
  g : ℝ
  c : J → ℝ
  hg : 0 ≤ g
  hc : ∀ i, 0 ≤ c i
  meas : Measurable X
  lp : MemLp X 2 ν
  zero : (∫ ω, X ω ∂ν) = 0
  variance : (∫ ω, X ω ^ 2 ∂ν) = g + ∑ i, (c i)^2/2
  transform : ∀ t : ℝ, (∀ i, c i * t < 1) →
    mgf X ν t = exp (g*t^2/2 + ∑ i, Marginal.atom (c i) t)

theorem Family.finite_atoms (h : Family ν H) :
    Nonempty (FiniteAtoms ν (centeredSquares ν H) J) := by
  obtain ⟨G,d,hd,he⟩ := h.diagonalize
  rw [he]
  refine ⟨⟨0,fun i => 2*d i,le_rfl,fun i => mul_nonneg (by norm_num) (hd.nonneg _),
    ?_,hd.sum_lp,hd.sum_zero,?_,?_⟩⟩
  · exact Finset.measurable_sum _ fun i _ => ((hd.meas i).pow_const _).sub measurable_const
  · rw [zero_add,hd.sum_var]
  intro t ht
  rw [zero_mul,zero_div,zero_add]
  exact hd.sum_mgf ht

omit [IsProbabilityMeasure ν] in
lemma Normal.mgf_formula (h : Normal ν X) (hm : Measurable X) (t : ℝ) :
    mgf X ν t = exp ((∫ ω, X ω ^ 2 ∂ν)*t^2/2) := by
  have hl : HasLaw X (gaussianReal 0 (∫ ω, X ω ^ 2 ∂ν).toNNReal) ν := ⟨hm.aemeasurable,h⟩
  rw [mgf_gaussianReal hl,zero_mul,zero_add,
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]

end Subthree.Frob.Loeb
