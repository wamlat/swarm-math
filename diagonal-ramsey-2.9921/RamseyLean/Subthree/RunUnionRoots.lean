import Subthree.LossIntersectionEq

/-! The simultaneous error bound applies to every tuple of distinct leaders, without requiring the components to be cliques. -/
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

theorem union_roots (R : Run P) (T S : Lists R.Row A R.pwr) (j : Bool)
    (k r : ℕ) (ord : ∀ i, A i ↪ ℕ) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) (z : Fin r → A i), Function.Injective z →
      (∀ l, z l ∈ T.leaders S ord i w) →
      |R.maskedX i (R.deleteAt S k i z) j w.1 w.2 - R.splitScore S j k i z w| ≤
        R.unionError T S j k r i w := by
  filter_upwards [R.matrix_input j] with i hi w z hz hl
  let a (l : Fin r) := R.highSets S j k i (z l)
  have hc (l q : Fin r) (he : l ≠ q) :
      ES.mass (R.columnWeights j i) (a l ∩ a q) * R.pwr i ≤ R.commonLoss T S j k i w := by
    dsimp only [a]
    rw [shared_eq]
    have hh := (Lists.leaders_distinct (hl l) (hl q)).mpr (hz.ne he)
    have hm (u : Fin r) := ((Lists.mem_leaders _).mp (hl u)).1
    exact sharedMass_le (R.columnWeights j i) (R.highSets S j k i) (R.pwr i) (hm l) (hm q) hh
  have hu := union_error (U := univ) (a := a) (ν := R.columnWeights j i)
    hi.size (div_nonneg (by norm_num) R.hc.le) hi.power hi.low (R.common_nn T S j k i w)
    (fun l _ q _ => hc l q) w.1 w.2
  rw [card_univ,Fintype.card_fin] at hu
  rw [maskedX,deleteAt,← loss_compl,splitScore]
  change |(R.overlapScore j i w.1 w.2 - _) - (R.overlapScore j i w.1 w.2 - _)| ≤ _
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact hu

end Subthree.Run
