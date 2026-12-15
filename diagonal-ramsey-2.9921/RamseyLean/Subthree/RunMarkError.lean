import Subthree.LossTestSize

/-! The geometric graph approximation error tends to zero when paired with the fixed-threshold comparison test. -/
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

abbrev CountChoice.sumMean (q : ℕ) (X : C.Amount q) :=
  R.hitMean (C.sideList q true) (C.sideList q false) X

def CountChoice.testMean (q : ℕ) (X H : C.Amount q) :=
  C.sumMean q (fun i l w v => X i l w v * H i l w v)

def CountChoice.errorAt (q m : ℕ) (j : Bool) : C.Amount q :=
  fun i _ w v => (C.data.batch m j).raw i w v - R.readPiece E j i (w,v)

theorem CountChoice.test_error (q k : ℕ) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in U,
      |C.testMean q (C.errorAt q m j) (C.difference q k m j) i| ≤ ε := by
  let T := C.sideList q true
  let S := C.sideList q false
  obtain ⟨M,hM⟩ := T.count_square S rfl
  have hz : Tendsto Prefix.speed atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := (hz.pow 3).mul_const ((2 * C.cutLevel q k j)^2 * M)
  rw [zero_pow (by decide : 3 ≠ 0),zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (sq_pos_of_pos he))] with m hm
  filter_upwards [hM,C.approx j m,C.difference_bound q k j,T.valid,S.valid]
    with i hi ha hd hu hv
  apply le_of_sq_le_sq _ he.le
  rw [sq_abs]
  exact (onHits_cs _ hu.nonneg hv.nonneg (hd m) (fun w =>
    (C.data.batch m j).raw i w.1 w.2 - R.readPiece E j i w)).trans
    ((mul_le_mul ha (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Weights.mean_nonneg _ fun _ => sq_nonneg _))
      (pow_nonneg (Prefix.speed_pos m).le _)).trans hm)

end Subthree.Run
