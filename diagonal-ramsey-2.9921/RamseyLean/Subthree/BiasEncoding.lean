import Subthree.BiasScale

/-! Every finite array of natural numbers can be recovered measurably from one positive linear combination. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]

def code (c : A → ℝ) (x : A → ℕ) := ∑ i, c i * (x i : ℝ)

lemma separates_on (S : Finset A) : ∃ c : A → ℝ, (∀ i, 0 < c i) ∧ ∀ x y : A → ℕ,
    (∑ i ∈ S, c i * (x i:ℝ)) = (∑ i ∈ S, c i * (y i:ℝ)) → ∀ i ∈ S, x i = y i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => one_pos,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨c,hc,hh⟩ := ih
    obtain ⟨a,ha,he⟩ := separating_scale (fun x : A → ℕ => (x i:ℝ))
      (fun x => ∑ j ∈ S, c j * (x j:ℝ))
    refine ⟨Function.update c i a,fun j => ?_,fun x y h j hj => ?_⟩
    · by_cases hj : j = i <;> simp [hj,ha,hc]
    have hu (x : A → ℕ) : ∑ j ∈ insert i S, Function.update c i a j * (x j:ℝ) =
        a * (x i:ℝ) + ∑ j ∈ S, c j * (x j:ℝ) := by
      rw [sum_insert hi,Function.update_self]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
    rw [hu,hu] at h
    obtain ⟨ht,hs⟩ := he x y h
    rcases mem_insert.mp hj with rfl|hj
    · exact_mod_cast ht
    exact hh _ _ hs j hj

theorem encoding (A : Type) [Fintype A] :
    ∃ c : A → ℝ, (∀ i, 0 < c i) ∧ MeasurableEmbedding (code c) := by
  obtain ⟨c,hc,hh⟩ := separates_on (univ : Finset A)
  exact ⟨c,hc,(measurable_of_countable _).measurableEmbedding
    (fun x y h => funext fun i => hh x y h i (mem_univ _))⟩

end Subthree.Frob.Loeb.Bias
