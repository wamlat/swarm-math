import Subthree.PrefixWeightedGap

/-! Small squared increments of the deletion losses control the weighted first moments of increments on the leaders. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}

abbrev CountChoice.changes (C : CountChoice R E) (q d k m : ℕ) (j : Bool) :=
  rowGap C.lists q d (C.removal q k j) (C.removal q m j)

theorem CountChoice.changes_small (C : CountChoice R E) (q d : ℕ) (j : Bool)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m ≥ k, ∀ᶠ i in U,
      (draws R.rowWeights i).mean (C.changes q d k m j i) ≤ ε := by
  let T := C.sideList q true
  let S := C.sideList q false
  let M := Labels.momentCap T.k (2*d+1) S.C
  have ht := Ultra.allowance_limit.mul_const M
  rw [zero_mul] at ht
  obtain ⟨r,h⟩ := (ht.eventually (ge_mem_nhds (half_pos he))).exists
  let a := Ultra.allowance r
  have ha : 0 < a := Ultra.allowance_pos r
  have hb : a^2 * M ≤ a*(ε/2) := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h ha.le
  filter_upwards [lost_cauchy (T := T) (S := S) (R := R) rfl rfl j
    (mul_pos ha (half_pos he))] with k hk
  intro m hm
  filter_upwards [hk m hm,T.count_moments S rfl (2*d+1)] with i hi ht
  apply le_of_mul_le_mul_left _ ha
  apply (rowGap_average C.lists q d (C.removal q k j) (C.removal q m j) a i).trans
  exact (add_le_add ((mul_le_mul_of_nonneg_left ht (sq_nonneg a)).trans hb) hi.le).trans_eq
    (by ring)

end Subthree.Run
