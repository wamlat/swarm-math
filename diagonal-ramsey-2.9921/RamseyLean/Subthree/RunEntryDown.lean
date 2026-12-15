import Subthree.RunEntryForm

/-! The fourth-root normalization in the generator family agrees exactly with the normalization of the graph square test. -/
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

lemma down_pair {n : ℕ} (hn : 0 < n) {A B : Type} [Fintype B] (u v : A → Vec B) (i j : A) :
    (n:ℝ) * ⟪Quad.scaleDown n u i, Quad.scaleDown n v j⟫^2 = ⟪u i,v j⟫^2 := by
  have he : ⟪u i,v j⟫ = √(n:ℝ) * ⟪Quad.scaleDown n u i,Quad.scaleDown n v j⟫ := by
    conv_lhs =>
      rw [← Quad.down_up hn u,← Quad.down_up hn v]
    rw [Quad.Partition.scaleUp,Quad.Partition.scaleUp,real_inner_smul_left,
      real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt (by positivity)]
  rw [he,mul_pow,Real.sq_sqrt (by positivity)]

end Subthree.Run
