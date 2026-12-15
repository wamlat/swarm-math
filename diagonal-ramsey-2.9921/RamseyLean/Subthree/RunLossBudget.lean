import Subthree.RunMatchFourth

/-! A uniform upper bound for the symmetrized energy, for arbitrary choices of columns at each graph index and label. -/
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

def lossBudget (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool)
    (a : ∀ i, A i → Finset (R.Col i)) (i : ℕ) :=
  lossEnergy (R.rowWeights i) (R.columnWeights j i) ((R.x i).entries j) ((R.x i).factor j)
    (T.f i) (S.f i) (a i)

lemma loss_budget_mono (T S : Lists R.Row A R.pwr) (j : Bool)
    (ha : ∀ i l, a i l ⊆ b i l) :
    ∀ᶠ i in U, R.lossBudget T S j a i ≤ R.lossBudget T S j b i := by
  filter_upwards [T.valid,S.valid] with i hu hv
  exact loss_energy_mono _ _ _ _ hu.nonneg hv.nonneg (ha i)

lemma loss_budget_full (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    Bounded (R.lossBudget T S j (fun _ _ => univ)) := by
  have ht := ((hit_overlap_bounded h h j).add (hit_overlap_bounded h g j)).add
    ((hit_overlap_bounded g h j).add (hit_overlap_bounded g g j))
  unfold lossBudget
  simp only [loss_total]
  exact ht

lemma loss_budget_bound (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (j : Bool) (a : ∀ i, A i → Finset (R.Col i)) :
    Bounded (R.lossBudget T S j a) := by
  apply (loss_budget_full h g j).mono
  filter_upwards [T.valid,S.valid,loss_budget_mono T S j
    (b := fun _ _ => univ) (a := a) (fun _ _ => subset_univ _)] with i hu hv hi
  unfold lossBudget
  rw [abs_of_nonneg (loss_energy_nn _ _ _ _ hu.nonneg hv.nonneg _)]
  exact hi

end Subthree.Run
