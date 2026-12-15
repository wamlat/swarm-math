import Subthree.LoebAssociatedSum

/-! The two colour pairs on the same conditional space. The residual of the regular pair after its Gaussian part is the quadratic pair. -/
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

def JointSample.quad (d : JointSample R) (j : Bool) (ω : d.Ω) := ω.1.2.2 j - d.gauss j ω

def JointSample.gaussianPair (d : JointSample R) (ω : d.Ω) : Plane :=
  (d.gauss true ω,d.gauss false ω)

def JointSample.quadraticPair (d : JointSample R) (ω : d.Ω) : Plane :=
  (d.quad true ω,d.quad false ω)

lemma JointSample.gauss_meas (d : JointSample R) (j : Bool) : Measurable (d.gauss j) :=
  (measurable_pi_apply j).comp measurable_snd.fst

lemma JointSample.quad_meas (d : JointSample R) (j : Bool) : Measurable (d.quad j) :=
  ((measurable_pi_apply j).comp measurable_fst.snd.snd).sub (d.gauss_meas j)

lemma JointSample.g_meas (d : JointSample R) : Measurable d.gaussianPair :=
  (d.gauss_meas true).prodMk (d.gauss_meas false)

lemma JointSample.q_meas (d : JointSample R) : Measurable d.quadraticPair :=
  (d.quad_meas true).prodMk (d.quad_meas false)

lemma Marks.regular_split (l : Marks d) :
    Compare.pair l.model = fun ω => d.gaussianPair ω + d.quadraticPair ω := by
  funext ω
  apply Prod.ext
  · exact (add_sub_cancel (d.gauss true ω) (ω.1.2.2 true)).symm
  · exact (add_sub_cancel (d.gauss false ω) (ω.1.2.2 false)).symm

end Subthree.Run
