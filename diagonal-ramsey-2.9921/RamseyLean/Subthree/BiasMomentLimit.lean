import Subthree.BiasJointRecursion

/-! A sequence of laws may live on a larger space carrying all auxiliary variables. Only their moments need to converge. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}
variable {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
  {F : ℕ → J → Ω' → ℝ}

structure MomentLimit (μ : Measure Ω') (F : ℕ → J → Ω' → ℝ)
    (ν : Measure Ω) (H : J → Ω → ℝ) : Prop where
  integrable : ∀ {A : Type} [Fintype A] (s : A → J), Integrable (monomial H s) ν
  tendsto : ∀ {A : Type} [Fintype A] (s : A → J),
    Tendsto (fun i => rawMoment μ (F i) s) atTop (𝓝 (rawMoment ν H s))

lemma cum_eq (ν : Measure Ω) (H : J → Ω → ℝ) (s : A → J) (ha : Nonempty A) :
    cumulant ν H s = rawMoment ν H s -
      ∑ p ∈ choices (Classical.choice ha), proper ν H s p := by
  rw [cumulant,dite_eq_left ha]
  congr 1

theorem MomentLimit.cum (h : MomentLimit μ F ν H) {A : Type} [Fintype A]
    [DecidableEq A] (s : A → J) :
    Tendsto (fun i => cumulant μ (F i) s) atTop (𝓝 (cumulant ν H s)) := by
  by_cases ha : Nonempty A
  · simp only [cum_eq _ _ s ha]
    refine (h.tendsto s).sub (tendsto_finsetSum _ ?_)
    intro p _
    by_cases hp : p ≠ whole A
    · simp only [proper,ite_eq_left hp]
      exact (h.cum (subword s p)).mul (h.tendsto (remainder s p))
    simp only [proper,ite_eq_right hp]
    exact tendsto_const_nhds
  have he {Ξ : Type} [MeasurableSpace Ξ] (ρ : Measure Ξ) (G : J → Ξ → ℝ) :
      cumulant ρ G s = 0 := by rw [cumulant,dite_eq_right ha]
  simp only [he]
  exact tendsto_const_nhds
termination_by Fintype.card A
decreasing_by exact card_block hp

end Subthree.Frob.Loeb.Bias
