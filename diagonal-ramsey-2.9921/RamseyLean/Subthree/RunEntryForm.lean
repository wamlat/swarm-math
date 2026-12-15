import Subthree.RunEntryScale

/-! Any real linear combination of a finite selection of rectangular entries remains admissible. -/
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
open Tensor
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

lemma entry_sum {A : Type} (s : Finset A) (K : A → Quad.Kernels R.Row)
    (h : ∀ a, R.AdmissibleEntry (K a)) : R.AdmissibleEntry (∑ a ∈ s, K a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact AdmissibleEntry.zero R
  | @insert a s ha ih => rw [sum_insert ha]; exact (h a).add ih

variable (r : Recipes R F) {A : Type} [Fintype A]

def Recipes.form (c : A → ℝ) (s : A → r.Index) : Quad.Kernels R.Row :=
  fun i w v => ∑ a, c a * Loeb.single r.left r.right (s a) i (w,v)

lemma Recipes.admissible (c : A → ℝ) (s : A → r.Index) : R.AdmissibleEntry (r.form c s) := by
  let G : A → Quad.Kernels R.Row :=
    fun a i w v => Loeb.single r.left r.right (s a) i (w,v)
  have he : r.form c s = ∑ a, c a • G a := by
    funext i w v
    simp only [form,Finset.sum_apply,G,Pi.smul_apply,smul_eq_mul]
  rw [he]
  apply entry_sum
  intro a
  apply AdmissibleEntry.smul
  let t := s a
  exact ⟨_,_,(r.D t.1 t.2.1).hx t.2.2,(r.D t.1 t.2.1).hy t.2.2,
    Eventually.of_forall fun _ _ _ => rfl⟩

end Subthree.Run
