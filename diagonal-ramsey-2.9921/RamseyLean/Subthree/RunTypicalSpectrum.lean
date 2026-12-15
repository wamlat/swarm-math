import Subthree.LikelihoodNegativePart

/-! The limiting references have bounded sizes and arbitrarily small negative spectral energy outside sets of vanishing mass. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}

lemma MixedHierarchy.typical_all {p : Sample → Prop}
    (hp : ∀ k l : ℕ, ∀ hkl : k ≤ l, ∀ i, ∀ B : G.Charts l i,
      ∀ a v, p (cellSample (G.nested hkl) B a v)) :
    ∀ᶠ X in G.typical, p X := by
  intro ε he
  refine Eventually.of_forall fun k => Eventually.of_forall fun l hkl =>
    Eventually.of_forall fun i B => ?_
  simp only [sampleMean,outside,Set.mem_ofPred_eq,hp k l hkl i B,ite_true,Weights.mean_const]
  exact he

theorem MixedHierarchy.typical_size :
    ∀ᶠ X in G.typical, ‖X.v‖ ≤ 2*(2/R.c) ∧ ‖X.matrix‖ ≤ 2*(2/R.c) := by
  apply G.typical_all
  intro k l hkl i B a v
  have hh := block_sizes (G.nested hkl) B a v
  have hc : 0 < 2/R.c := by have := R.hc; positivity
  rw [cellSample,sampleOf_T]
  exact ⟨hh.1.trans (by linarith),hh.2⟩

theorem MixedHierarchy.typical_negative (he : 0 < ε) :
    ∀ᶠ X in G.typical, X.negative < ε := by
  apply G.typical_small Sample.negative_nn he
  intro δ hd
  obtain ⟨b,_,hb⟩ := G.positive_response
  refine Eventually.of_forall fun k => Eventually.of_forall fun l hkl => ?_
  filter_upwards [hb k _ (half_pos hd)] with i hi B
  apply lt_of_le_of_lt _ (half_lt_self hd)
  apply Weights.mean_le
  intro a
  obtain ⟨P,hP,_,ht⟩ := hi l hkl B a
  apply le_trans _ ht
  apply Weights.mean_mono
  intro v
  have hw := (cellSample (G.nested hkl) B a v).negative_bound (P := P v) (hP v)
  have heq : (cellSample (G.nested hkl) B a v).matrix = quadMatrix (G.nested hkl) B a v :=
    sampleOf_T _ _ _
  exact hw.trans_eq (congrArg (fun T : Matrix (R.quadIndex i) (R.quadIndex i) ℝ =>
    ‖T - P v‖^2) heq)

end Subthree.Run
