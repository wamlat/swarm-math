import Subthree.BiasArrays

/-! A family of moment recursions sufficient for independence from the complete count array. -/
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

def Recurs (ν : Measure Ω) (D : K → Ω → ℕ) (H : J → Ω → ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (s : A → J) (S : Finset K) (c : ↥S → ℝ), (∀ i, 0 < c i) →
    ∀ d : A → ℝ, ∃ C, Mixed (moments ν (packed S c D) (linear d s H)) C

def Separate (ν : Measure Ω) (D : K → Ω → ℕ) (H : J → Ω → ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (s : A → J), IndepFun (block H s) (state D) ν

theorem Recurs.separate [IsProbabilityMeasure ν] (h : Recurs ν D H) (hd : FactorialLaw ν D)
    (hg : Family ν H) : Separate ν D H := by
  intro A _ s
  apply indep_project hd.state_meas
  exact fun S => indep_packed hd hg (h s S)

lemma Separate.comp {E : Type} [MeasurableSpace E] {f : (A → ℝ) → E}
    (h : Separate ν D H) (s : A → J) (hf : Measurable f) :
    IndepFun (f ∘ block H s) (state D) ν :=
  (h s).comp hf measurable_id

end Subthree.Frob.Loeb.Bias
