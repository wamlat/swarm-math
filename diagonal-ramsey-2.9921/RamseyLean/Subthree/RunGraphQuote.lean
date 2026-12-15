import Subthree.RunGraphBox

/-! Unmasked rectangle bounds provide the precise finite inequalities required by the graph reduction. -/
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


def PlainAt (R : Run P) (G : Bool → R.Scores) (m : Ramsey.Mode) (M D : ℝ) (L : Filter ℕ) :=
  ∀ n : ℕ, ∀ᶠ i in L, ∀ b : Ramsey.Box (R.graph G i),
    b.score = (R.graph G i).value m (fun _ => univ) →
      Ramsey.Quote b M D m 0 (Ultra.allowance n)

theorem RectangleBound.plain (h : R.RectangleBound
    (R.hitScore m.which (R.modeScore G m) M) D) (ho : m.ordered = false) :
    R.PlainAt G m M D U := by
  intro n
  filter_upwards [h _ (allowance_pos n)] with i hi
  rintro ⟨A,B,f⟩ hf
  change f = _ at hf
  subst f
  apply Ramsey.Quote.plain ho rfl
  change (R.fullBox G m i A B).hit m.which M ≤
    (D+0)*(R.fullBox G m i A B).mass + Ultra.allowance n
  rw [full_hit G m M i A B,full_mass G m i A B,add_zero]
  exact hi _ _

theorem PlainAt.keep (h : R.PlainAt G m M D U) :
    Ultra.Retain (R.PlainAt G m M D) :=
  Ultra.Retain.schedule h

end Subthree.Run
