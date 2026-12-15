import Subthree.RunRestSquare

/-! Admissible tests against weakly vanishing arrays include every fixed deleted score and every bounded finite code. -/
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

def PositionTest (R : Run P) (T S : Lists R.Row A R.pwr) (H : R.Positions A) :=
  ∀ X : ℕ → R.Positions A, R.WeakHits T S X → R.HitSquare T S X → R.Against T S X H

lemma position_lost (T : Lists R.Row A R.pwr) (g : S.μ = R.rowWeights)
    (j : Bool) (k : ℕ) : R.PositionTest T S (R.lost S j k) :=
  fun _ hx _ => hx.lost g j k

lemma PositionTest.sub {G : R.Positions A} (hh : R.PositionTest T S H)
    (hg : R.PositionTest T S G) :
    R.PositionTest T S (fun i l w v => H i l w v - G i l w v) :=
  fun _ hx hs => (hh _ hx hs).sub (hg _ hx hs)

lemma position_pattern (T S : Lists R.Row A R.pwr) {I : Type} [Fintype I]
    (y : ∀ i, R.Row i → A i → I) (φ : ∀ i, R.Row i → A i → I → ℝ)
    {C : ℝ} (hc : 0 < C) (hφ : ∀ i w l z, |φ i w l z| ≤ C) :
    R.PositionTest T S (fun i l w v => φ i w l (y i v l)) :=
  fun _ hx _ => hx.pattern y φ hc hφ

lemma PositionTest.approx (ht : ∀ δ : ℝ, 0 < δ →
    ∃ G : R.Positions A, R.PositionTest T S G ∧
      ∀ᶠ i in U, R.hitMean T S (fun i l w v => (H i l w v - G i l w v)^2) i ≤ δ) :
    R.PositionTest T S H := by
  intro X hx hs
  apply hs.extend
  intro δ hd
  obtain ⟨G,hg,ho⟩ := ht δ hd
  exact ⟨G,hg X hx hs,ho⟩

end Subthree.Run
