import Subthree.RunMarkRoot

/-! The tested error at an intermediate threshold splits into the root pairing, the count approximation and the retained overlap. -/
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
variable (C : CountChoice R E)

def CountChoice.residual (q k : ℕ) (j : Bool) : C.Amount q :=
  R.rest (C.sideList q false) j k

lemma CountChoice.test_split (q m n : ℕ) (j : Bool) (H : C.Amount q) (i : ℕ) :
    C.testMean q (fun i l w v => C.removal q n j i l w v - C.localValue q m j i l w v) H i =
      C.testMean q (C.remainder q m j) H i - C.testMean q (C.errorAt q m j) H i -
      C.testMean q (C.residual q n j) H i := by
  simp only [testMean,sumMean,hitMean,← onHits_sub]
  congr 1
  funext l w v
  rw [← sub_mul,← sub_mul,C.remainder_eq]
  change (C.removal q n j i l w v - _) * _ =
    (_ - _ - (R.overlapScore j i w v - C.removal q n j i l w v)) * _
  ring

theorem CountChoice.intermediate (hr : C.RootEstimate) (q k : ℕ) (j : Bool)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ᶠ i in U,
      C.testMean q (fun i l w v => C.removal q n j i l w v - C.localValue q m j i l w v)
        (C.difference q k m j) i ≤ 3*ε := by
  filter_upwards [C.test_error q k j he] with m hm
  have ht := C.difference_test q k m j
  have hv := (hr q m j _ ht).eventually (ge_mem_nhds he)
  filter_upwards [(ht.rest rfl rfl j).small he] with n hn
  filter_upwards [hm,hv,hn] with i h1 h2 h3
  rw [C.test_split]
  have h4 : |C.testMean q (C.residual q n j) (C.difference q k m j) i| < ε := h3
  linarith only [h2,(abs_le.mp h1).1,(abs_lt.mp h4).1]

end Subthree.Run
