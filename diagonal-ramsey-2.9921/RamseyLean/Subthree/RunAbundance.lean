import Subthree.RunUniformPower

/-! A positive lower probability at each fixed length for the free test and the two clique tests. -/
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


def Abundant (R : Run P) (H : ∀ k i, R.Tuple k i → Prop) :=
  ∀ k, ∃ a : ℝ, 0 < a ∧ ∀ L : ℝ, ∀ᶠ i in U,
    ∃ u : R.Tuple k i → ℝ, (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧ (∀ v, 0 < u v → H k i v) ∧
      ∀ ρ : Weights (R.Row i), (∀ w, ρ.mass w ≤ L * (R.rowWeights i).mass w) →
        a ≤ (draws k ρ).mean u

lemma abundant_free (R : Run P) : R.Abundant (fun _ _ _ => True) := by
  intro k
  refine ⟨1,zero_lt_one,fun L => ?_⟩
  filter_upwards with i
  refine ⟨fun _ => 1,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => trivial,?_⟩
  intro ρ _
  rw [Weights.mean_const]

theorem abundant_clique (R : Run P) (j : Bool) : R.Abundant (fun _ => R.clique j) := by
  obtain ⟨d,hd,ht⟩ := R.row_cliques
  intro k
  refine ⟨ES.lower d k,ES.lower_pos hd k,fun L => ?_⟩
  filter_upwards [ht k L] with i hi
  refine ⟨ES.flag (R.rowColour i) j,ES.flag_mem _ _,?_,fun ρ hρ => hi ρ hρ j⟩
  intro v hv
  apply (R.clique_iff j).mpr
  by_contra hn
  simp [ES.flag,hn] at hv

end Subthree.Run
