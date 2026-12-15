import Subthree.BiasCount

/-! Decode the count variables and test the Gaussian block by all scalar projections. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}
variable [IsProbabilityMeasure ν]

theorem indep_of_linear_block {X : Ω → ℝ} (hx : Measurable X)
    (hh : ∀ i, Measurable (H i)) (h : ∀ d : A → ℝ, IndepFun X (linear d s H) ν) :
    IndepFun X (block H s) ν := by
  apply indep_linear hx (block_meas hh s)
  intro L K
  obtain ⟨d,hd⟩ := scalar_block K s H
  rw [hd]
  exact (h d).comp L.measurable measurable_id

theorem indep_packed (h : FactorialLaw ν D) (hh : Family ν H)
    (hm : ∀ c : ↥S → ℝ, (∀ i, 0 < c i) → ∀ d : A → ℝ,
      ∃ C, Mixed (moments ν (packed S c D) (linear d s H)) C) :
    IndepFun (block H s) (Poisson.project S ∘ state D) ν := by
  obtain ⟨c,hc,he⟩ := encoding ↥S
  have hi : IndepFun (packed S c D) (block H s) ν := by
    apply indep_of_linear_block (packed_entire h _ _).meas hh.meas
    intro d
    obtain ⟨C,hC⟩ := hm c hc d
    exact (pair_law h hh hc s d).independent hC
  have hu := hi.symm.comp measurable_id he.measurable_invFun
  have hv : he.invFun ∘ packed S c D = Poisson.project S ∘ state D :=
    funext fun _ => he.leftInverse_invFun _
  rw [hv] at hu
  exact hu

end Subthree.Frob.Loeb.Bias
