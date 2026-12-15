import Subthree.BiasUnchanged

/-! Pass cumulant suppression through the count approximation and discard all auxiliary variables by projection. -/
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
  {F : ℕ → K → Ω' → ℝ} {pr : Ω' → Ω} {R : K → Ω → ℝ} {D : K → Ω → ℕ}

theorem stage_limit [IsFiniteMeasure μ] (hp : Measurable pr)
    (hr : ∀ k, Measurable (R k)) (hh : ∀ j, Measurable (H j))
    (hd : Dominated μ F (fun k => R k ∘ pr))
    (ht : ∀ i, Thin μ (Sum.elim (F i) (fun j => H j ∘ pr)) kind) :
    Thin (μ.map pr) (Sum.elim R H) kind := by
  have hq (j : J) : Powers μ (H j ∘ pr) :=
    powers_of_law (ht 0).toMomentLaw (.inr j) ((hh j).comp hp)
  have he (i : K ⊕ J) : Sum.elim (fun k => R k ∘ pr) (fun j => H j ∘ pr) i =
      Sum.elim R H i ∘ pr := by cases i <;> rfl
  have hl := (hd.join (Dominated.fixed hq)).limit
  rw [funext he] at hl
  exact (hl.map hp (Sum.rec hr hh)).thin ht

theorem count_limit [IsFiniteMeasure μ] (hp : Measurable pr)
    (hr : ∀ k, Measurable (D k)) (hh : ∀ j, Measurable (H j))
    (hd : Dominated μ F (fun k ω => (D k (pr ω):ℝ)))
    (ht : ∀ i, Thin μ (Sum.elim (F i) (fun j => H j ∘ pr)) kind) :
    Thin (μ.map pr) (together D H) kind :=
  stage_limit (R := fun k ω => (D k ω:ℝ)) hp (fun k => (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hr k)) hh hd ht

end Subthree.Frob.Loeb.Bias
