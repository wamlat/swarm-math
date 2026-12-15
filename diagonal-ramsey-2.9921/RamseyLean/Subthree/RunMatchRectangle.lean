import Subthree.LoebFourthPair

/-! On each graph rectangle the limit of the overlap weighted by a match count is nonnegative. -/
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

lemma match_overlap_square (j : Bool) (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) :
    Square (draws R.rowWeights) (fun i w =>
      Lists.paired (T.matchKernel S) i w * flatten (R.overlapScore j) i w) := by
  have hs := Lists.count_powers T S (g.trans h.symm) 2
  rw [h] at hs
  exact fourth_pair hs (R.overlap_fourth j)

theorem match_rectangle (j : Bool) (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (U₁ U₂ : Event R.Row) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun i => (draws R.rowWeights i).mean
      (masked (box U₁ U₂) (fun i w => Lists.paired (T.matchKernel S) i w *
        flatten (R.overlapScore j) i w) i)) U (𝓝 a) := by
  have hs := match_overlap_square j h g
  have ht := hs.converges.on_event hs (box U₁ U₂)
  refine ⟨_,?_,ht⟩
  have hc := ((signCost_limit T.k S.k ((2+Ent.C (s.price j) R.δ)/(R.c/2))
    (Weighted.cost (s.price j) R.δ R.c) T.C S.C).comp R.pwr_limit).neg
  rw [neg_zero] at hc
  apply le_of_tendsto_of_tendsto hc ht
  filter_upwards [T.valid,S.valid,R.matrix_input j] with i hf hg hi
  rw [h] at hf
  rw [g] at hg
  unfold Loeb.masked
  simp only [Function.comp_apply,mark_box]
  exact (transfer_input hi).rectangle hf hg (R.ratio_mem j i)
    (fun w => ⟨mark_nn U₁ i w,mark_le U₁ i w⟩)
    (fun w => ⟨mark_nn U₂ i w,mark_le U₂ i w⟩)

end Subthree.Run
