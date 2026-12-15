import Subthree.RunDeletionSum

/-! Approximation by masked batches with an arbitrary fixed number of orders of polynomial growth for each tolerance. -/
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

variable {i : ℕ} {F ε a : ℝ}

variable {Y : R.Keeps i} {Q : Ramsey.Box (R.graph G i)}


def DeletedLimit (R : Run P) (G : Bool → R.Scores) (j : Bool) (t F b c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (M : ℝ), ∀ᶠ i in U,
    ∃ B : Ramsey.Batch (R.graph G i), R.Fits G j t M k i B ∧
      |B.total (fun r => r.hit (some j) F) - b| ≤ ε ∧
      |B.total Ramsey.Box.mass - c| ≤ ε ∧ |F * B.total Ramsey.Box.linear| ≤ ε

theorem DeletedLimit.along (h : R.DeletedLimit G j t F b c) (hp : R.DeletionPrice j t F D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F) (hd : 0 ≤ D) :
    Along (R.graph G) (.deleted j t) F D b c 0 U := by
  intro n
  have he := Ultra.allowance_pos n
  obtain ⟨k,M,hk⟩ := h _ he
  filter_upwards [hk,hp.sum ht hf hd G k M he] with i hi hj
  obtain ⟨B,hb,h₁,h₂,h₃⟩ := hi
  obtain ⟨hh,ha⟩ := hj B hb
  refine ⟨⟨B,Ultra.allowance n,R.tiny F k i,hh,(abs_of_pos he).le,ha,h₁,h₂,?_⟩⟩
  rw [sub_zero]
  exact h₃

end Subthree.Run
