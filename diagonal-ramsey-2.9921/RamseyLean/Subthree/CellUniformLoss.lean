import Subthree.CellGraphLoss

/-! Uniformity before taking graph limits. Within-cell tests can be chosen independently for each graph and each label. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

lemma choose_tests (P : Level W) (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (Z : Event W → Seq (Cols I)) (ε : ℝ) (i : ℕ) :
    ∃ f : P.Label → W i → ℝ, (∀ a w, |f a w| ≤ 1) ∧
      (P.graphLoss μ x Z i f < ε → ∀ g, (∀ a w, |g a w| ≤ 1) → P.graphLoss μ x Z i g < ε) := by
  by_cases he : ∀ g, (∀ a w, |g a w| ≤ 1) → P.graphLoss μ x Z i g < ε
  · exact ⟨fun _ _ => 0,by simp,fun _ => he⟩
  push Not at he
  obtain ⟨g,hg,hb⟩ := he
  exact ⟨g,hg,fun hl => (hb.not_gt hl).elim⟩

lemma graph_uniform (P : Level W) (h : HasMoments μ x) (Z : Event W → Seq (Cols I))
    {ε : ℝ} (he : ∀ f : P.Label → Mask W, (∀ a, ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1) →
      P.loss μ (model Z) (actual h) f < ε) :
    ∀ᶠ i in U, ∀ f, (∀ a w, |f a w| ≤ 1) → P.graphLoss μ x Z i f < ε := by
  choose g hg htest using P.choose_tests μ x Z ε
  let f := fun a => (⟨fun i => g i a,1,Eventually.of_forall fun i => hg i a⟩ : Mask W)
  have hf (a) : ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1 := Eventually.of_forall fun i => hg i a
  filter_upwards [(P.graph_lim h Z hf).eventually (gt_mem_nhds (he f hf))] with i hi
  exact htest i hi


end Level

end Cells

end Subthree.Frob
