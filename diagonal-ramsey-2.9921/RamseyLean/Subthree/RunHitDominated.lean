import Subthree.RunRegularNull

/-! A uniform fourth moment for a dominating row kernel gives a second moment bound over matched positions. -/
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

lemma HitSquare.dominated (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    {x : ∀ i, Pair R.Row i → ℝ}
    (hx : Square (draws R.rowWeights) (fun i w => x i w ^ 2))
    (he : ∀ᶠ i in U, ∀ l w v, K i l w v ^ 2 ≤ x i (w,v) ^ 2) :
    R.HitSquare T S (fun _ => K) := by
  have hs := T.count_square S (g.trans h.symm)
  rw [h] at hs
  obtain ⟨B,hb⟩ := Bounded.add hs hx
  apply HitSquare.fixed (M := B)
  filter_upwards [hb,he,T.valid,S.valid] with i hi hj hu hv
  apply le_trans _ ((le_abs_self _).trans hi)
  apply le_trans (onHits_mono (R.rowWeights i) hu.nonneg hv.nonneg (hj))
  rw [onHits_plain,← Weights.mean_add]
  apply Weights.mean_mono
  intro w
  change T.matchKernel S i w.1 w.2 * x i w ^ 2 ≤ _
  generalize T.matchKernel S i w.1 w.2 = a
  generalize x i w ^ 2 = b
  nlinarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

end Subthree.Run
