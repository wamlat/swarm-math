import Subthree.RunHitNull

/-! Second moment bounds over matches are stable under subtraction. -/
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

lemma HitSquare.fixed {M : ℝ} (h : ∀ᶠ i in U,
    R.hitMean T S (fun i l w v => K i l w v ^ 2) i ≤ M) :
    R.HitSquare T S (fun _ => K) :=
  ⟨|M|+1,by positivity,fun _ => h.mono fun _ hi =>
    hi.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

lemma HitSquare.sub (hx : R.HitSquare T S X) (hy : R.HitSquare T S Y) :
    R.HitSquare T S (fun m i l w v => X m i l w v - Y m i l w v) := by
  obtain ⟨B,hb,hx⟩ := hx
  obtain ⟨C,hc,hy⟩ := hy
  refine ⟨2 * B + 2 * C,by positivity,fun k => ?_⟩
  filter_upwards [hx k,hy k,T.valid,S.valid] with i hu hv ht hs
  exact (hit_square_sub (R := R) (A := A) (i := i) _ _ _ ht.nonneg hs.nonneg
    (X k i) (Y k i)).trans (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
    (mul_le_mul_of_nonneg_left hv (by norm_num)))

end Subthree.Run
