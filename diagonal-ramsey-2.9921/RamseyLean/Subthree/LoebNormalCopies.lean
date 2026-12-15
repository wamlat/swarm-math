import Subthree.LoebFamilyMean

/-! A sum of scalar Gaussian observations from two independent draws has its prescribed centred normal law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}

variable [IsProbabilityMeasure ν]

theorem normal_copies (hx : Normal ν X) (hy : Normal ν Y) (mx : Measurable X)
    (my : Measurable Y) (lx : MemLp X 2 ν) (ly : MemLp Y 2 ν) :
    Normal (ν.prod ν) (fun ω => X ω.1 + Y ω.2) := by
  have ho : (∫ ω, X ω.1 * Y ω.2 ∂ν.prod ν) = 0 := by
    rw [integral_prod_mul,hx.mean mx,zero_mul]
  have hs := orthogonal_sum (lx.comp_fst ν) (ly.comp_snd ν) ho 1 1
  simp only [one_mul] at hs
  rw [integral_fun_fst (fun w => X w ^ 2),integral_fun_snd (fun w => Y w ^ 2),
    probReal_univ,one_smul,one_smul] at hs
  have h₁ : 0 ≤ ∫ ω, X ω ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ ω, Y ω ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  rw [Normal,hs,Real.toNNReal_add h₁ h₂]
  have he := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod (μ := ν) (ν := ν) mx my)
    ⟨(mx.comp measurable_fst).aemeasurable,(fst_map ν mx).trans hx⟩
    ⟨(my.comp measurable_snd).aemeasurable,(snd_map ν my).trans hy⟩
  rw [add_zero] at he
  exact he

end Subthree.Frob.Loeb
