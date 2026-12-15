import Subthree.BiasIndependent

/-! There is a positive scale at which a linear combination separates every distinct pair of values from a countable domain. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]

lemma positive_fresh {J : Type} [Countable J] (f : J → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≠ f i := by
  have he : ∃ x, x ∉ Set.range (log ∘ f) := by
    by_contra! h
    exact Set.not_countable_univ ((Set.countable_range (log ∘ f)).mono fun x _ => h x)
  obtain ⟨x,hx⟩ := he
  refine ⟨exp x,exp_pos x,fun i hi => hx ⟨i,?_⟩⟩
  rw [Function.comp_apply,← hi,log_exp]

lemma separating_scale {J : Type} [Countable J] (f g : J → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y, a*f x + g x = a*f y + g y → f x = f y ∧ g x = g y := by
  obtain ⟨a,ha,hh⟩ := positive_fresh (fun p : J × J => (g p.2 - g p.1)/(f p.1 - f p.2))
  refine ⟨a,ha,fun x y he => ?_⟩
  have h : f x = f y := by
    by_contra h
    apply hh (x,y)
    exact (eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith)
  rw [h] at he
  exact ⟨h,add_left_cancel he⟩

end Subthree.Frob.Loeb.Bias
