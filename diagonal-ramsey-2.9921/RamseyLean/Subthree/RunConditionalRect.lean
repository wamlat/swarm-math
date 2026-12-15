import Subthree.LoebMixedSquare

/-! Finite rectangle orthogonality forces conditional orthogonality for every nested family of row types. -/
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

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair R.Row) → Ω} {H K : Bool → Ω → ℝ}

theorem conditional_rect (hp : Monotone p)
    (h : Reads (R.side E) (R.side E) Y H) (h' : Reads (R.side F) (R.side F) Y K)
    {j k : Bool} (hr : KernelRect (R := R) (R.part E j) (R.part F k)) :
    ∀ᵐ z ∂typesLaw R.rowWeights p,
      (∫ ω, H j ω * K k ω ∂Loeb.kernel R.rowWeights p Y z) = 0 := by
  have hm : Measurable (fun ω => H j ω * K k ω) := (h.2 j).1.mul (h'.2 k).1
  have hz := rect_zero hp h.1 hm (h.mixed h' j k)
    (mixed_square _ _ _ _ j k)
  refine (hz ?_).mono fun _ hu => hu.2
  intro A B
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hr (ε/2) (by positivity)] with i hi
  rw [Real.dist_eq,sub_zero]
  change |(draws R.rowWeights i).mean (masked _ (fun i w =>
    R.readPiece E j i w * R.readPiece F k i w) i)| < ε
  rw [R.readPiece_eq,R.readPiece_eq]
  have hd := finite_box R.rowWeights A B (fun i x y =>
    R.kernel (R.part E j) i x y * R.kernel (R.part F k) i x y) i
  unfold flatten
  rw [hd]
  exact (hi (fin A i) (fin B i)).trans_lt (half_lt_self he)

end Subthree.Run
