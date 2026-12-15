import Subthree.RunEntrySign

/-! A single vector in the generated quadratic space represents the square pairing against every row operator. -/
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
open Tensor _root_.Matrix
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

theorem AdmissibleEntry.pairing (h : R.AdmissibleEntry K) :
    ∃ v ∈ Generator.generated R.quadRows, ∀ D : RowOp R.Row R.pwr,
      Tendsto (fun i => (R.rowWeights i).avg (fun w z => R.kernel D i w z * K i w z ^ 2))
        U (𝓝 ⟪v,D.elem⟫) := by
  obtain ⟨x,y,hx,hy,hk⟩ := h
  obtain ⟨A,ha,hA⟩ := hx.realize
  obtain ⟨B,hb,hB⟩ := hy.realize
  refine ⟨_,Generator.pair_mem ha hb,fun D => ?_⟩
  rw [project_inner,project_ops D.bounded]
  apply (image_inner (A.pair B) D.rep).congr'
  filter_upwards [hk] with i hi
  change ⟪A.T i * (B.T i)ᵀ,D.rep.val i⟫ = _
  rw [hA,hB,Quad.matrix,Quad.matrix,Quad.feature_kernel,
    ← R.kernel_encode D i,real_inner_comm,encode_inner,Weights.avg_rows]
  simp only [hi,sq]

end Subthree.Run
