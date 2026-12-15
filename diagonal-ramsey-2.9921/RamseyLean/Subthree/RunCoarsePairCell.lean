import Subthree.CoarseSignalBound

/-! For each cell of positive limiting mass the raw coefficient pair moments are eventually bounded. -/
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

open Weighted
variable {K : ℕ → Type} [∀ i, Fintype (K i)]
  {x : ∀ i, R.Row i → Vec (K i)} {D H : Level R.Row}
variable {p : ℕ} {z : ∀ i, R.Col i → Vec (K i)}

def rawPair (j : Bool) (x : ∀ i, R.Row i → Vec (K i)) (T : Event R.Row) (p i : ℕ) :=
  pairMoment (R.columnWeights j i) (R.pwr i)
    (signal (condition R.rowWeights T i) (x i) (R.normalized j i) (R.pwr i)) p

lemma rawPair_cell (j : Bool) (hx : HasMoments R.rowWeights x) (hp : 0 < prob R.rowWeights T)
    (p : ℕ) : ∃ C : ℝ, ∀ᶠ i in U, rawPair j x T p i ≤ C := by
  rcases p with _|p
  · exact ⟨1,Eventually.of_forall fun i => by
      simp [rawPair,pairMoment,Weights.mean_const]⟩
  let d := Sections.order (4*(p+1))
  obtain ⟨B,hb⟩ := hx (2*d+2)
  refine ⟨signalCost (p+1) (Ent.rate (s.price j) R.δ R.c)
    (Weighted.cost (s.price j) R.δ R.c) (2*Real.exp 1) B (prob R.rowWeights T/2),?_⟩
  filter_upwards [R.matrix_input j,hb,(prob_lim R.rowWeights T).eventually
    (lt_mem_nhds (half_lt_self hp))] with i hi hg hu
  have hq : gramMoment (R.rowWeights i) (x i) (Sections.order d) ≤ B := by
    rw [Sections.order,Nat.mul_comm _ 2]
    exact (le_abs_self _).trans hg
  exact signal_bound (fun _ hf => hi.tests.col_exp hf) hi.op hi.tests.positive hi.budget (by omega)
    (condition_density _ _ i) (fun w => by
      rw [abs_of_nonneg (mark_nn _ _ _)]
      exact mark_le _ _ _) (half_pos hp) hu.le hi.power hi.low hq

end Subthree.Run
