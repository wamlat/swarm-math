import Subthree.RunEntryDown

/-! Every admissible entry has asymptotically nonnegative square pairing with the original graph score. -/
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

theorem AdmissibleEntry.sign (h : R.AdmissibleEntry K) (j : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, -ε ≤ (R.rowWeights i).avg (fun w v =>
      R.kernel (R.overlap j) i w v * K i w v ^ 2) := by
  obtain ⟨x,y,⟨k,C,hx⟩,⟨l,D,hy⟩,hk⟩ := h
  let A := max C D
  let B := max ((C^2*2)^2) ((D^2*2)^2)
  have ha : 1 ≤ A := hx.exists.choose_spec.one.trans (le_max_left _ _)
  filter_upwards [hx,hy,hk,R.square_sign j B ha (by exact le_rfl : (1:ℝ) ≤ 1) he]
    with i h1 h2 hi hs
  have hu := h1.fit
  have hv := h2.fit
  have ht := hs (x := Quad.scaleDown (R.pwr i) (x i)) (z := Quad.scaleDown (R.pwr i) (y i))
    (f := fun _ => 1) (g := fun _ => 1)
    ⟨hu.power,fun w => (hu.length w).trans (le_max_left _ _),hu.fourth.trans (le_max_left _ _)⟩
    ⟨hv.power,fun w => (hv.length w).trans (le_max_right _ _),hv.fourth.trans (le_max_right _ _)⟩
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ => ⟨zero_le_one,le_rfl⟩)
  refine ht.trans_eq ?_
  rw [← Weights.avg_scale,R.kernel_overlap]
  apply congrArg (R.rowWeights i).avg
  funext w v
  rw [hi,one_mul,one_mul,mul_left_comm,down_pair h1.power]

end Subthree.Run
