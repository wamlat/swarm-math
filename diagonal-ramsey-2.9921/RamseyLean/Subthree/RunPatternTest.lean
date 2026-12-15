import Subthree.LossYoung

/-! Finite position codes and differences of fixed tests are stable under the iterated limits. -/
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

theorem WeakHits.pattern (hx : R.WeakHits T S X) {I : Type} [Fintype I]
    (y : ∀ i, R.Row i → A i → I) (φ : ∀ i, R.Row i → A i → I → ℝ)
    {C : ℝ} (hc : 0 < C) (hφ : ∀ i w l z, |φ i w l z| ≤ C) :
    R.Against T S X (fun i l w v => φ i w l (y i v l)) := by
  apply Against.of_bound (Fintype.card I * C) (by positivity)
  intro ε he
  filter_upwards [hx ε he] with k hk
  filter_upwards [hk,T.valid,S.valid] with i hi hf hg
  exact hi.pattern hf.nonneg hg.nonneg (y i) (φ i) hc (hφ i)

theorem Against.sub {G : R.Positions A} (hh : R.Against T S X H) (hg : R.Against T S X G) :
    R.Against T S X (fun i l w v => H i l w v - G i l w v) := by
  unfold Against at *
  simpa only [hitMean,mul_sub,onHits_sub,sub_zero] using hh.sub hg

lemma Against.small (hh : R.Against T S X H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ i in U, |R.hitMean T S
      (fun i l w v => X k i l w v * H i l w v) i| < ε := by
  have ht := (Metric.tendsto_nhds.mp hh ε he)
  simp only [Real.dist_eq,sub_zero] at ht
  exact ht

end Subthree.Run
