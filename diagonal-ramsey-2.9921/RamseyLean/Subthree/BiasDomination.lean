import Subthree.BiasPowers

/-! Almost sure coordinate convergence with integrable power bounds controls every product on a fibre. -/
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

structure Dominated (ν : Measure Ω) (F : ℕ → J → Ω → ℝ) (H : J → Ω → ℝ) : Prop where
  meas : ∀ i j, Measurable (F i j)
  target : ∀ j, Measurable (H j)
  majorant : ∀ j, ∃ V, Powers ν V ∧ ∀ i, ∀ᵐ ω ∂ν, |F i j ω| ≤ V ω
  point : ∀ j, ∀ᵐ ω ∂ν, Tendsto (fun i => F i j ω) atTop (𝓝 (H j ω))

variable {F : ℕ → J → Ω → ℝ} {V : J → Ω → ℝ}

omit [DecidableEq A] in
lemma mono_bound (hv : ∀ j, ∀ᵐ ω ∂ν, |H j ω| ≤ V j ω) (s : A → J) :
    ∀ᵐ ω ∂ν, ‖monomial H s ω‖ ≤ monomial V s ω := by
  filter_upwards [ae_all_iff.mpr fun i => hv (s i)] with ω h
  rw [Real.norm_eq_abs,monomial,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i

omit [DecidableEq A] in
lemma Dominated.mono_point (h : Dominated ν F H) (s : A → J) :
    ∀ᵐ ω ∂ν, Tendsto (fun n => monomial (F n) s ω) atTop (𝓝 (monomial H s ω)) := by
  filter_upwards [ae_all_iff.mpr fun i => h.point (s i)] with ω hw
  exact tendsto_finsetProd _ fun i _ => hw i

end Subthree.Frob.Loeb.Bias
