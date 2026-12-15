import Subthree.AverageParameters

/-! A fixed tuple length and density bound give a uniform estimate over all admissible laws. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}


theorem Power.uniform (h : R.Power H K d) (k : ℕ) (D a : ℝ) (ha : d^k < a) :
    ∀ᶠ i in U, ∀ τ : Weights (R.Tuple k i),
      Ent.Density τ (R.sample k i) D → (∀ v, 0 < τ.mass v → H k i v) →
      payoff (R.rowWeights i) τ (K i) < a := by
  classical
  let P := fun i (τ : Weights (R.Tuple k i)) =>
    Ent.Density τ (R.sample k i) D ∧ (∀ v, 0 < τ.mass v → H k i v) ∧
      a ≤ payoff (R.rowWeights i) τ (K i)
  have hc (i : ℕ) : ∃ τ, (∃ σ, P i σ) → P i τ := by
    by_cases hi : ∃ σ, P i σ
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    exact ⟨R.sample k i,fun h => (hi h).elim⟩
  choose τ ht using hc
  rw [← Ultrafilter.frequently_iff_eventually,Filter.Frequently]
  intro hn
  have he : ∀ᶠ i in U, P i (τ i) := by
    filter_upwards [hn] with i hi
    apply ht
    push Not at hi
    exact hi
  have hh := (h k τ D (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2.1)).eventually ha
  obtain ⟨i,hi,hc⟩ := (he.and hh).exists
  exact hc.not_ge hi.2.2

end Subthree.Run
