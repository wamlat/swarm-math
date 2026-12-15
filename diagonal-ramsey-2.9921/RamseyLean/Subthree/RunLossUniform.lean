import Subthree.RunLossMasks

/-! Every fixed deletion threshold gives a bounded amount, and the changes are uniformly small in the sum of squares over matches. -/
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

def lostCap (R : Run P) (S : Lists R.Row A R.pwr) (j : Bool) (k : ℕ) :=
  (2 / R.c)^2 * R.highCap S j k

lemma lost_cap (g : S.μ = R.rowWeights) (j : Bool) (k : ℕ) :
    0 ≤ R.lostCap S j k ∧ ∀ᶠ i in U, ∀ l w v,
      |R.lost S j k i l w v| ≤ R.lostCap S j k := by
  obtain ⟨h,hb⟩ := high_cap g j k
  refine ⟨mul_nonneg (sq_nonneg _) h,?_⟩
  filter_upwards [hb,R.matrix_input j] with i hi hu
  exact fun l w v => masked_of_mass hu.size (div_nonneg (by norm_num) R.hc.le)
    hu.power hu.low (hi l) w v

theorem lost_cauchy (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m ≥ k, ∀ᶠ i in U, R.hitMean T S (fun i l v w =>
      (R.lost S j k i l v w - R.lost S j m i l v w)^2) i < ε := by
  filter_upwards [hit_cauchy h g j (R.highSets S j) (fun _ _ => high_mono ..) he] with k hk
  intro m hm
  have he' (i l v w) : (R.lost S j k i l v w - R.lost S j m i l v w)^2 =
      (R.lost S j m i l v w - R.lost S j k i l v w)^2 := by ring
  simp_rw [he']
  exact hk m hm

end Subthree.Run
