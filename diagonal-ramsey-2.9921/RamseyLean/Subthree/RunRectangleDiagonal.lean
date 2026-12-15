import Subthree.AverageDiagonal

/-! The value assigned to the diagonal does not affect the asymptotic rectangle estimates. -/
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

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}


def hitScore (R : Run P) (q : Option Bool) (S : R.Scores) (M : ℝ) (i : ℕ) (w v : R.Row i) :=
  min M (Ramsey.payoff q ((R.x i).C.edge w.val v.val) (S i w v))

lemma row_decay (R : Run P) (M : ℝ) :
    Tendsto (fun i => M*(2*exp (-R.c*(R.x i).N))) U (𝓝 0) := by
  have h := (((ES.decays (neg_lt_zero.mpr R.hc) 0).comp R.grows).const_mul 2).const_mul M
  simp only [sub_zero,Function.comp_apply,mul_zero] at h
  exact fun _ hs => large (h hs)

lemma RectangleBound.diagonal (h : R.RectangleBound K D) (hm : 0 ≤ M)
    (hk : R.InRange K M) (ht : ∀ i w, T i w w ≤ M)
    (he : ∀ i w v, w ≠ v → T i w v = K i w v) :
    R.RectangleBound T D := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),(R.row_decay M).eventually (ge_mem_nhds (half_pos hε))]
    with i hi hj
  intro A B
  refine (rect_diagonal (fun w => (hk i w w).1) (ht i) (he i) hm (by positivity)
    (R.row_atom i)).trans ?_
  exact (add_le_add (hi A B) hj).trans_eq (by rw [add_assoc,add_halves])

end Subthree.Run
