import Subthree.LossLimit

/-! With the graph limit taken first the retained overlap vanishes against every pair of bounded position-dependent row factors. -/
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

def WeakHits (R : Run P) (T S : Lists R.Row A R.pwr) (X : ℕ → R.Positions A) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ i in U,
    FactorBound (R.rowWeights i) (T.f i) (S.f i) (X k i) ε

def Against (R : Run P) (T S : Lists R.Row A R.pwr) (X : ℕ → R.Positions A)
    (H : R.Positions A) :=
  Tendsto (fun p : ℕ × ℕ => R.hitMean T S
    (fun i l w v => X p.1 i l w v * H i l w v) p.2) ((atTop : Filter ℕ).curry U) (𝓝 0)

theorem rest_weak (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    R.WeakHits T S (R.rest S j) := by
  intro ε he
  filter_upwards [sub_cost_limit T.k S.k ((2+Ent.C (s.price j) R.δ)/(R.c/2))
    (Weighted.cost (s.price j) R.δ R.c) T.C S.C R.pwr_limit he] with k hk
  filter_upwards [hk,T.valid,S.valid,R.matrix_input j] with i hi hf hg ht
  rw [h] at hf
  rw [g] at hg
  intro u v hu hv
  exact ((transfer_input ht).signed_hits hf hg (R.ratio_mem j i)
    (Ultra.allowance_pos k) (Labels.tolerance_le k) hu hv).trans hi.le

end Subthree.Run
