import Subthree.LossUnionBound

/-! Delete the union of all high-response sets in each colour. The cost grows at most linearly with tuple length. -/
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
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

def deleteAt (R : Run P) (S : Lists R.Row A R.pwr) (k i : ℕ) {r : ℕ} (z : Fin r → A i) :
    R.Keeps i :=
  fun j => (univ.biUnion (fun l => R.highSets S j k i (z l)))ᶜ

def unionCap (R : Run P) (S : Lists R.Row A R.pwr) (k r : ℕ) :=
  (r:ℝ) * max (R.highCap S true k) (R.highCap S false k)

lemma delete_small (g : S.μ = R.rowWeights) (k r : ℕ) :
    ∀ᶠ i in U, ∀ z : Fin r → A i,
      R.SmallDeletion i (R.deleteAt S k i z) (R.unionCap S k r) := by
  filter_upwards [eventually_all.mpr fun j => (high_cap g j k).2] with i hi
  intro z j
  rw [deleteAt,compl_compl]
  have ht := union_mass (ν := R.columnWeights j i)
    (U := univ) (a := fun l => R.highSets S j k i (z l)) (fun _ _ => hi j _)
  rw [card_univ,Fintype.card_fin] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  cases j
  · exact le_max_right _ _
  exact le_max_left _ _

end Subthree.Run
