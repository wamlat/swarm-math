import Subthree.LossExceptional

/-! Finite-code approximations of a bounded test can be used as soon as they agree on all matches off a vanishing exceptional event. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}

lemma PositionTest.stable (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (hu : T.Binary) (hv : S.Binary) {C : ℝ} (hc : 0 < C)
    (hx : ∀ i l w v, |H i l w v| ≤ C) (G : ℕ → R.Positions A)
    (hy : ∀ r i l w v, |G r i l w v| ≤ C) (hg : ∀ r, R.PositionTest T S (G r))
    (D : ℕ → Event (Pair R.Row))
    (hd : Tendsto (fun r => prob (draws R.rowWeights) (D r)) atTop (𝓝 0))
    (he : ∀ r, ∀ᶠ i in U, ∀ w : Pair R.Row i, w ∉ D r i →
      ∀ l ∈ T.found S i w, H i l w.1 w.2 = G r i l w.1 w.2) :
    R.PositionTest T S H := by
  have hs := T.count_square S (g.trans h.symm)
  rw [h] at hs
  apply PositionTest.approx
  intro δ hδ
  have ht : 0 < (2*C)^2 := by positivity
  obtain ⟨r,hr⟩ := (hs.rare hd (div_pos hδ ht)).exists
  refine ⟨G r,hg r,?_⟩
  filter_upwards [he r,hr] with i hi hp
  refine (hit_exceptional _ (hu i) (hv i) (mark (D r) i) (hx i) (hy r i) ?_).trans ?_
  · intro w
    by_cases hw : w ∈ D r i
    · exact Or.inl (ite_eq_left hw)
    exact Or.inr ⟨ite_eq_right hw,hi w hw⟩
  exact (le_div_iff₀' ht).mp hp

end Subthree.Run
