import Subthree.RunEntryPairing

/-! The projection equality transfers the square test from the full score directly to its quadratic part. -/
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
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

theorem ThreePieces.projected_sign (h : R.ThreePieces E F Z) (j : Bool)
    (hk : R.AdmissibleEntry K) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun i => (R.rowWeights i).avg (fun w v =>
      R.kernel (R.part F j) i w v * K i w v ^ 2)) U (𝓝 a) := by
  obtain ⟨v,hv,ht⟩ := hk.pairing
  have hp := Submodule.starProjection_inner_eq_zero (R.overlap j).elem v hv
  have he : (R.part F j).elem = Generator.target R.quadRows (R.overlap j) := (h.2 j).second
  change ⟪(R.overlap j).elem - Generator.target R.quadRows (R.overlap j),v⟫ = 0 at hp
  rw [← he,inner_sub_left,real_inner_comm v,real_inner_comm v] at hp
  refine ⟨_,?_,ht (R.part F j)⟩
  rw [← sub_eq_zero.mp hp]
  by_contra! hn
  have hc := ge_of_tendsto (ht (R.overlap j)) (hk.sign j (show 0 < -⟪v,(R.overlap j).elem⟫ / 2
    from half_pos (neg_pos.mpr hn)))
  linarith

end Subthree.Run
