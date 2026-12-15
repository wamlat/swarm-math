import Subthree.RunPositionCount

/-! At any position, each entry of its mark is bounded by the total number of matches through the end of the prefix. -/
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

lemma hit_profile (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t) (u : Fin (t+1)) :
    R.HitSquare (lists B q true) (lists B q false)
      (fun _ => atMark B h (fun z => z u)) := by
  apply HitSquare.dominated rfl rfl ((lists B t true).count_powers (lists B t false) rfl 2)
  apply Eventually.of_forall
  intro i l w v
  rw [← Lists.found_eq (Prefix.binary B t true) (Prefix.binary B t false)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
    ((card_filter_le _ _).trans (card_filter_le _ _))) _

def outsideTerm (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t)
    (u : Fin (t+1)) (J : CountTerm R.rowWeights R.pwr) : R.Positions (Pos B q) :=
  fun i l w v => J.raw i w v - atMark B h (fun z => z u) i l w v

lemma hit_outside (B : Prefix.Input R.rowWeights R.pwr) (h : q ≤ t)
    (u : Fin (t+1)) (J : CountTerm R.rowWeights R.pwr) :
    R.HitSquare (lists B q true) (lists B q false) (fun _ => outsideTerm B h u J) :=
  HitSquare.sub (hit_term J rfl rfl) (hit_profile B h u)

end Subthree.Run
