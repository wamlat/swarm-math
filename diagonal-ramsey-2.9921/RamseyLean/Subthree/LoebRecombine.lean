import Subthree.RunFiniteCorrelation

/-! Every family of finite linear combinations of a Gaussian family is again jointly Gaussian. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

def Form (H : J → Ω → ℝ) (X : Ω → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (c : A → ℝ) (s : A → J), X = linear c s H

theorem Family.forms (h : Family ν H) (hf : ∀ i, Form H (G i)) : Family ν G := by
  choose D e c s he using hf
  let _ := e
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · rw [he]
    exact linear_meas h.meas _ _
  · rw [he]
    exact h.linear_lp _ _
  intro B _ a b
  let T := Σ i : B, D (b i)
  let u (x : T) := s (b x.1) x.2
  let v (x : T) := a x.1 * c (b x.1) x.2
  have hv : linear a b G = linear v u H := by
    funext ω
    simp only [linear,he,v,u,T,Fintype.sum_sigma,mul_sum,mul_assoc]
  rw [hv]
  exact h.projection _ _

theorem Family.take (h : Family ν H) (s : K → J) : Family ν (fun k => H (s k)) :=
  ⟨fun k => h.meas (s k),fun k => h.lp (s k),fun A _ c t => h.normal A c (s ∘ t)⟩

end Subthree.Frob.Loeb
