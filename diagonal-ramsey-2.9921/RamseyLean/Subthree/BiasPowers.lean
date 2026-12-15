import Subthree.BiasClosed

/-! Power integrability is preserved under finite products, by successively using the square integrability of each power. -/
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

structure Powers (ν : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  int : ∀ n : ℕ, Integrable (fun ω => X ω ^ n) ν

lemma Powers.lp (h : Powers ν X) (n : ℕ) : MemLp (fun ω => X ω ^ n) 2 ν := by
  apply (memLp_two_iff_integrable_sq (h.meas.pow_const n).aestronglyMeasurable).mpr
  simp_rw [← pow_mul]
  exact h.int _

lemma Powers.mul (h : Powers ν X) (h' : Powers ν Y) :
    Powers ν (fun ω => X ω * Y ω) := by
  refine ⟨h.meas.mul h'.meas,fun n => ?_⟩
  simp only [mul_pow]
  exact (h.lp n).integrable_mul (h'.lp n)

omit [Fintype A] in
lemma Powers.prod [IsFiniteMeasure ν] {U : A → Ω → ℝ} (h : ∀ i, Powers ν (U i)) (S : Finset A) :
    Powers ν (fun ω => ∏ i ∈ S, U i ω) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨measurable_const,fun _ => integrable_const _⟩
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

omit [DecidableEq A] in
lemma Powers.monomial_int [IsFiniteMeasure ν] (h : ∀ j, Powers ν (H j)) (s : A → J) :
    Integrable (monomial H s) ν := by
  simpa only [pow_one] using! (Powers.prod (U := fun a => H (s a))
    (fun _ => h _) univ).int 1

end Subthree.Frob.Loeb.Bias
