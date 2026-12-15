import Subthree.RunPositionProfile

/-! Convergence for every sequence of pairs of sublists gives a uniform estimate over all bounded products of position-dependent row weights. -/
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
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}

def RowTests (R : Run P) (T S : Lists R.Row A R.pwr) (K : R.Positions A) :=
  ∀ p q : ∀ i, R.Row i → A i → Prop,
    Tendsto (fun i => onHits (R.rowWeights i)
      (takeRow (T.f i) (p i)) (takeRow (S.f i) (q i)) (K i)) U (𝓝 0)

theorem RowTests.weak (ht : R.RowTests T S K) : R.WeakHits T S (fun _ => K) := by
  intro ε he
  apply Eventually.of_forall
  intro _
  let a (i : ℕ) (p q : R.Row i → A i → Prop) :=
    |onHits (R.rowWeights i) (takeRow (T.f i) p) (takeRow (S.f i) q) (K i)|
  suffices h : ∀ᶠ i in U, ∀ p q, a i p q ≤ ε/4 by
    filter_upwards [h] with i hi
    simpa only [show 4*(ε/4) = ε by ring] using bound_from_rows hi
  by_contra hn
  let bad i := ∃ p q, ε/4 < a i p q
  have hb : ∀ᶠ i in U, bad i := by
    rw [← Ultrafilter.frequently_iff_eventually]
    simpa only [Filter.Frequently,bad,not_exists,not_lt] using hn
  have hw i : ∃ p q, bad i → ε/4 < a i p q := by
    by_cases hi : bad i
    · obtain ⟨p,q,h⟩ := hi
      exact ⟨p,q,fun _ => h⟩
    exact ⟨fun _ _ => False,fun _ _ => False,fun h => (hi h).elim⟩
  choose p q hq using hw
  have hp := (ht p q).abs
  rw [abs_zero] at hp
  obtain ⟨i,hi,hj⟩ := (hb.and (hp.eventually (ge_mem_nhds
    (show 0 < ε/4 by positivity)))).exists
  exact (hq i hi).not_ge hj

end Subthree.Run
