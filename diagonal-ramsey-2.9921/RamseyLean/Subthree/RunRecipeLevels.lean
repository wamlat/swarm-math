import Subthree.RunRecipeGaussian

/-! A single nested type sequence keeps both masks of each generator and accommodates additional countably many tests and labels. -/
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
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}

variable {ι κ : Type} [Countable ι] [Countable κ]

def Recipes.maskLevel (r : Recipes R F) (x : r.Index × Bool × ℕ) : Level R.Row :=
  let D := r.D x.1.1 x.1.2.1
  rowGrid (if x.2.1 then (D.f x.1.2.2).f else (D.g x.1.2.2).f) x.2.2

theorem Recipes.levels (r : Recipes R F) (Z : Projector R.Row)
    (T : ι → TestArray R.rowWeights) (q : κ → Level R.Row) :
    ∃ p : ℕ → Level R.Row, Monotone p ∧
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧ r.visible p ∧
      Prepared (R.side Z) (R.side Z) p ∧ r.prepared Z p ∧ (∀ j, (T j).ready p) := by
  let A := Loeb.plan (R.side Z) (R.side Z)
  let B := Loeb.plan (joinSide (R.side Z) r.left) (joinSide (R.side Z) r.right)
  obtain ⟨p,hp,hq,ht⟩ := universal_sequence (Sum.elim T (Sum.elim A B)) (Sum.elim q r.maskLevel)
  have hv := ht p (Eventually.of_forall fun _ => le_rfl)
  refine ⟨p,hp,fun k => hq (.inl k),?_,fun w => hv (.inr (.inl w)),
    fun w => hv (.inr (.inr w)),fun j => hv (.inl j)⟩
  intro n j a
  exact ⟨fun m => (hq (.inr (r.pick n j a,true,m))).exists,
    fun m => (hq (.inr (r.pick n j a,false,m))).exists⟩

end Subthree.Run
