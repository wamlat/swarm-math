import Subthree.RunWeakHits

/-! Control of a fixed test follows from bounds by arbitrarily small multiples of a fixed constant. -/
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

lemma Against.of_bound (M : ℝ) (hm : 0 ≤ M) (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ᶠ i in U, |R.hitMean T S
      (fun i l w v => X k i l w v * H i l w v) i| ≤ M * ε) :
    R.Against T S X H := by
  rw [Against,Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < M+1 := by positivity
  have hu : M * (ε/(M+1)) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith
  change ∀ᶠ k in atTop, ∀ᶠ i in U, dist (R.hitMean T S
    (fun i l w v => X k i l w v * H i l w v) i) 0 < ε
  filter_upwards [h _ (div_pos he hp)] with k hk
  filter_upwards [hk] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi.trans_lt hu

theorem WeakHits.lost (hx : R.WeakHits T S X) (g : S.μ = R.rowWeights) (j : Bool) (k : ℕ) :
    R.Against T S X (R.lost S j k) := by
  obtain ⟨hd,ha⟩ := high_cap g j k
  apply Against.of_bound (R.highCap S j k * (2/R.c)^2) (mul_nonneg hd (sq_nonneg _))
  intro ε he
  filter_upwards [hx ε he] with m hm
  filter_upwards [hm,ha,R.matrix_input j,T.valid,S.valid] with i hi ht hl hu hv
  exact hi.loss (div_pos (by norm_num) R.hc) hl.power hl.low hu.nonneg hv.nonneg hl.size hd ht

end Subthree.Run
