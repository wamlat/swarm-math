import Subthree.RunLossBudget

/-! Even the asymmetric row weights have a uniform summed second moment for all masks. -/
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

def positionScore (R : Run P) (j : Bool) (a : ∀ i, A i → Finset (R.Col i)) (i : ℕ) :=
  removed (R.columnWeights j i) ((R.x i).entries j) ((R.x i).factor j) (a i)

lemma hit_bounded (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    ∃ M : ℝ, ∀ᶠ i in U, ∀ a : A i → Finset (R.Col i),
      onHits (R.rowWeights i) (T.f i) (S.f i) (fun l v w =>
        Weighted.masked (R.columnWeights j i) ((R.x i).entries j) ((R.x i).factor j)
          (a l) v w ^ 2) ≤ M := by
  obtain ⟨M,hM⟩ := loss_budget_full h g j
  refine ⟨M,?_⟩
  filter_upwards [hM,T.valid,S.valid] with i hi ht hs
  intro a
  refine le_trans ?_ ((le_abs_self _).trans hi)
  apply le_trans _ (loss_energy_mono _ _ _ _ ht.nonneg hs.nonneg (fun l => subset_univ (a l)))
  apply Weights.mean_mono
  intro w
  apply sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (le_add_of_nonneg_right (hs.nonneg _ _))
    (le_add_of_nonneg_left (ht.nonneg _ _)) (hs.nonneg _ _)
    (add_nonneg (ht.nonneg _ _) (hs.nonneg _ _))

lemma hit_increment (T S : Lists R.Row A R.pwr) (j : Bool) (ha : ∀ i l, a i l ⊆ b i l) :
    ∀ᶠ i in U, R.hitMean T S (fun i l v w =>
      (R.positionScore j b i l v w - R.positionScore j a i l v w)^2) i ≤
        R.lossBudget T S j b i - R.lossBudget T S j a i := by
  filter_upwards [T.valid,S.valid] with i ht hs
  exact loss_increment _ _ _ _ ht.nonneg hs.nonneg (ha i)

end Subthree.Run
