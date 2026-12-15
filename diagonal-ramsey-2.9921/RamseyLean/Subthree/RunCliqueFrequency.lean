import Subthree.RunRowColour

/-! For each fixed tuple length, the lower bound holds uniformly over all fixed density bounds on the row law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open ES Observe


theorem row_cliques :
    ∃ d : ℝ, 0 < d ∧ ∀ (k : ℕ) (M : ℝ), ∀ᶠ i in U, ∀ μ : Weights (R.Row i),
      (∀ v, μ.mass v ≤ M * (R.rowWeights i).mass v) →
      ∀ j, lower d k ≤ frequency (R.rowColour i) j μ k := by
  obtain ⟨d,hd,hm⟩ := many_cliques R.hc
  refine ⟨d,hd,?_⟩
  intro k M
  filter_upwards [large (R.grows.eventually (hm k (|M| * 2)))] with i hi
  intro μ hμ
  apply hi (R.rowColour i) μ (R.row_bad i)
  intro v
  rw [mul_assoc]
  exact (hμ v).trans (mul_le_mul (le_abs_self M) (R.row_atom i v)
    ((R.rowWeights i).nonneg v) (abs_nonneg M))

lemma clique_iff {i k : ℕ} {v : R.Tuple k i} (j : Bool) :
    R.clique j i v ↔ OrderedClique (R.rowColour i) j v := by
  constructor
  · intro h a b hn
    exact ⟨fun he => (h a b hn).1 (congrArg Subtype.val he),(h a b hn).2⟩
  intro h a b hn
  exact ⟨fun he => (h a b hn).1 (Subtype.ext he),(h a b hn).2⟩

end Subthree.Run
