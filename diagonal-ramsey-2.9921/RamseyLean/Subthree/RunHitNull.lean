import Subthree.RunRegularHits

/-! A fixed array vanishes against position tests if it obeys the uniform rectangle and second moment bounds. -/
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

def NullHits (R : Run P) (T S : Lists R.Row A R.pwr) (K : R.Positions A) :=
  ∀ H : R.Positions A, R.PositionTest T S H →
    Tendsto (R.hitMean T S (fun i l w v => K i l w v * H i l w v)) U (𝓝 0)

theorem NullHits.of_weak (hk : R.WeakHits T S (fun _ => K))
    (hs : R.HitSquare T S (fun _ => K)) : R.NullHits T S K := by
  intro H hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,ht⟩ := ((hh _ hk hs).small he).exists
  simpa only [Real.dist_eq,sub_zero] using ht

lemma NullHits.add (hk : R.NullHits T S K) (hh : R.NullHits T S H) :
    R.NullHits T S (fun i l w v => K i l w v + H i l w v) := by
  intro G hg
  unfold hitMean
  simpa only [hitMean,add_mul,onHits_add,add_zero] using (hk _ hg).add (hh _ hg)

lemma NullHits.sum {I : Type} [Fintype I] {K : I → R.Positions A}
    (h : ∀ a, R.NullHits T S (K a)) (c : I → ℝ) :
    R.NullHits T S (fun i l w v => ∑ a, c a * K a i l w v) := by
  intro G hg
  have he i :
      (R.hitMean T S (fun i l w v => (∑ a, c a * K a i l w v) * G i l w v)) i =
      ∑ a, c a * (R.hitMean T S (fun i l w v => K a i l w v * G i l w v)) i := by
    simp only [hitMean,onHits,← Weights.mean_scale,← mean_fin]
    congr 1
    funext w
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [show R.hitMean T S (fun i l w v => (∑ a, c a * K a i l w v) * G i l w v) =
      fun i => ∑ a, c a * (R.hitMean T S (fun i l w v => K a i l w v * G i l w v)) i from funext he]
  simpa only [mul_zero,sum_const_zero] using
    tendsto_finsetSum univ (fun a _ => (h a _ hg).const_mul (c a))

end Subthree.Run
