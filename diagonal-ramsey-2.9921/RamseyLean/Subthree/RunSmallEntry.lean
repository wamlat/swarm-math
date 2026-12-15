import Subthree.LoebSmallPair

/-! The small-pair bound tends to zero against every bounded row operator in the graph sequence. -/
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

open Tensor
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {x y : ∀ i, R.Row i → Vec (I i)}

lemma operator_estimate (D : RowOp R.Row R.pwr) :
    ∀ᶠ i in U, Op (encode (R.rowWeights i) (R.rowWeights i) (R.kernel D i))
      (D.C/(R.pwr i:ℝ)) := by
  filter_upwards [D.bound] with i hi
  rw [R.kernel_encode]
  intro _ _ B
  have hv := Op.smul hi (R.pwr i:ℝ)⁻¹ B
  rw [abs_of_nonneg (by positivity : 0 ≤ (R.pwr i:ℝ)⁻¹),← div_eq_inv_mul] at hv
  exact hv

theorem entry_zero (D : RowOp R.Row R.pwr) (hx : Quad.Family R.rowWeights R.pwr x)
    (hy : Quad.Family R.rowWeights R.pwr y) :
    Tendsto (fun i => (R.rowWeights i).avg (fun w z =>
      R.kernel D i w z * ⟪x i w,y i z⟫)) U (𝓝 0) := by
  obtain ⟨k,C,hu⟩ := hx
  obtain ⟨l,B,hv⟩ := hy
  have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    R.pwr_limit)).const_div_atTop (D.C*(C+B))
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hu,hv,operator_estimate (R := R) D,ht.eventually (gt_mem_nhds he)]
    with i hi hj ho hb
  rw [Real.dist_eq,sub_zero]
  exact (small_pair hi hj D.nn ho).trans_lt hb

end Subthree.Run
