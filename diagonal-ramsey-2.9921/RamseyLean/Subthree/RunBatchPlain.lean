import Subthree.ApproximationAlong

/-! For a bounded number of unmasked rectangles only convergence of the hit and mass sums remains. -/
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

open Approximation
variable {L : Filter ℕ}


lemma within_limit {f : ℕ → ℝ} {a ε : ℝ} (h : Tendsto f L (𝓝 a)) (he : 0 < ε) :
    ∀ᶠ i in L, |f i - a| ≤ ε := by
  simpa only [sub_self,abs_zero] using
    ((h.sub_const a).abs.eventually (ge_mem_nhds (show |a-a| < ε by simp [he])))

lemma batch_accuracy (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, (k:ℝ) * Ultra.allowance n ≤ ε := by
  have h := Ultra.allowance_limit.const_mul (k:ℝ)
  rw [mul_zero] at h
  exact (h.eventually (ge_mem_nhds he)).exists

theorem PlainAt.batch (h : R.PlainAt G m M D L) (ho : m.ordered = false)
    (B : ∀ i, Ramsey.Batch (R.graph G i))
    (hs : ∀ᶠ i in L, (B i).size ≤ k ∧ ∀ j, ((B i).box j).score =
      (R.graph G i).value m (fun _ => univ))
    (ha : Tendsto (fun i => (B i).total (fun r => r.hit m.which M)) L (𝓝 b))
    (hb : Tendsto (fun i => (B i).total Ramsey.Box.mass) L (𝓝 c)) :
    Along (R.graph G) m M D b c 0 L := by
  intro n
  have he := Ultra.allowance_pos n
  obtain ⟨l,hl⟩ := batch_accuracy k he
  filter_upwards [hs,h l,within_limit ha he,within_limit hb he] with i hi hg hp hq
  refine ⟨⟨B i,0,Ultra.allowance l,fun j => hg _ (hi.2 j),?_,?_,hp,hq,?_⟩⟩
  · exact abs_zero.trans_le he.le
  · have hp' := Ultra.allowance_pos l
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.1) hp'.le).trans hl
  simp [Ramsey.Mode.coeff,ho,he.le]

end Subthree.Run
