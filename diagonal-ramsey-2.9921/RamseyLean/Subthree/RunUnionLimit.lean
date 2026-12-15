import Subthree.RunUnionReading

/-! At fixed threshold, deleting a union has the same limit as subtracting the losses separately. -/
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
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

lemma CountChoice.err_zero (C : CountChoice R E) (j : Bool) (q m k : ℕ) :
    Converges (Loeb.draws R.rowWeights) (C.errAt j q m k) (fun _ => 0) :=
  vanishing_mean (R.unionError_nn _ _ j m k)
    (unionError_zero (T := C.sideList q true) (S := C.sideList q false) rfl rfl j m k)

theorem CountChoice.GraphJumps.union_limit (a : C.GraphJumps J) (j : Bool) (t : ℝ)
    (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) :
    Converges (Loeb.draws R.rowWeights) (C.orderedUnion j t M h m T z)
      (C.totals J j t M q m ((heads r) ⁻¹' T) z) := by
  filter_upwards [a.split_limit j t M h m T z,(a.captures q).exact_value,
    C.err_zero j q m k,C.err_zero (!j) q m k] with x hx he hu hv
  have ht := ((hu.add (hv.const_mul |t|)).const_mul M).const_mul
    ((J.lengthAt q x:ℝ)^k)
  simp only [mul_zero,add_zero] at ht
  have hz : Tendsto (fun i => sampled (C.orderedUnion j t M h m T z) x i -
      sampled (C.orderedSplit j t M h m T z) x i) U (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [he,C.union_gap j t hm h m T z] with i hi hb
    have hh := hb (x.val i)
    rw [hi] at hh
    exact hh
  simpa only [sub_add_cancel,zero_add] using hz.add hx

end Subthree.Run
