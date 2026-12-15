import Subthree.RunTestApproximation

/-! The retained score has a uniform second moment over matches, including every threshold. -/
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

lemma hit_square_sub (μ : Weights (R.Row i)) (f g : R.Row i → A i → ℝ)
    (hf : ∀ w l, 0 ≤ f w l) (hg : ∀ w l, 0 ≤ g w l)
    (x y : A i → R.Row i → R.Row i → ℝ) :
    onHits μ f g (fun l w v => (x l w v - y l w v)^2) ≤
      2 * onHits μ f g (fun l w v => x l w v ^ 2) +
      2 * onHits μ f g (fun l w v => y l w v ^ 2) := by
  rw [← onHits_scale,← onHits_scale,← onHits_add]
  exact onHits_mono μ hf hg fun l w v => by nlinarith only [sq_nonneg (x l w v + y l w v)]

theorem rest_square (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    R.HitSquare T S (R.rest S j) := by
  obtain ⟨B,hB⟩ := hit_overlap_bounded h g j
  obtain ⟨C,hC⟩ := hit_bounded h g j
  refine ⟨2*|B|+2*|C|+1,by positivity,fun k => ?_⟩
  filter_upwards [hB,hC,T.valid,S.valid] with i hi hj hf hg
  apply (hit_square_sub (R := R) (A := A) (i := i) _ _ _ hf.nonneg hg.nonneg
    (fun _ => R.overlapScore j i) (R.lost S j k i)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hi.trans (le_abs_self _))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((hj _).trans (le_abs_self _)) (by norm_num))).trans
    (le_add_of_nonneg_right zero_le_one)

end Subthree.Run
